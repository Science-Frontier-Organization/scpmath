import Visits

/- A strengthening of the local pebbling bound for arbitrary interval-pass
   traces. A recursive network specifies actual route obligations. -/
namespace Phase6B.LocalPrice
open Classical Phase6B.Band Phase6B.Visits Phase6B.Stack Phase6B.Semantic
     Phase6B.LocalCount
noncomputable section
variable {A : Type}

def Left (P : TraceOf A) (U : Block A) := hits P U.input (256*U.w)
def Right (P : TraceOf A) (U : Block A) := hits P U.output (256*U.w)

def Admissible (U : Block A) := Owns U U.input ∧ Owns U U.output

inductive Network (E : A → A → Prop) : Block A → List (Block A) → Prop
  | leaf {U : Block A} : U.w = 1 → Admissible U →
      (∀ j < 256, ∀ i < 256, Route E U (U.output j) (U.input i)) →
      Network E U [U]
  | fork {h : Nat} {U L R : Block A} {l r} : 0 < h → U.w = 2*h → L.w = h → R.w = h →
      Admissible U → Network E L l → Network E R r →
      Link E h U.input (256*U.w) L L.input →
      Link E h U.input (256*U.w) R R.input →
      Link E h U.input (256*U.w) U U.output →
      Link E h L.output (256*L.w) R R.input →
      Link E h R.output (256*R.w) U U.output →
      Network E U (U::(l++r))

variable {P : TraceOf A} {U : Block A} {W : List (Block A)} {E : A → A → Prop}

theorem facts (tree : Network E U W) :
    U ∈ W ∧ Admissible U ∧ 0 < U.w ∧ W.length+1 = 2*U.w := by
  induction tree with
  | leaf one own _ => exact ⟨List.mem_cons_self,own,by omega,by simp [one]⟩
  | fork pos ww ll rr own _ _ _ _ _ _ _ il ir =>
    refine ⟨List.mem_cons_self,own,by omega,?_⟩
    rw [List.length_cons,List.length_append]
    omega

theorem inactive {j i : Nat} (wt : U.w = 1) (zero : fee P [U] i < 1) :
    ¬Busy P U U.output i j := by
  intro busy
  unfold Busy at busy
  have k := List.length_pos_of_mem busy
  rw [List.length_map] at k
  simp only [fee,total,excess,wt] at zero
  omega

theorem original (step : Pass E P) (wt : U.w = 1) (ok : Admissible U)
    (routes : ∀ j < 256, ∀ i < 256, Route E U (U.output j) (U.input i)) :
    Rule (fee P [U]) (Left P U) (Right P U) U.w := by
  rw [wt]
  apply Band.leaf
  · intro i low
    have h := one P (W:=[U]) List.mem_cons_self ok.1 i
    unfold Left
    omega
  intro a b _ lo hi seen
  have many := available P (W:=[U]) List.mem_cons_self ok.2 a b
  unfold Right at seen
  have found : ∃ j < 256*U.w, Free P U U.output a b j := by
    apply Classical.byContradiction
    intro no
    have z := empty_count (Free P U U.output a b) (256*U.w)
      (fun j hj f => no ⟨j,hj,f⟩)
    omega
  obtain ⟨j,hj,⟨i,ai,ib,mem⟩,clearA,clearB⟩ := found
  have own := ok.2.2 j hj
  have hot : 1 ≤ fee P [U] i := by
    apply Nat.le_of_not_gt
    intro zero
    exact inactive (j:=j) wt zero (List.mem_map.mpr
      ⟨U.output j,sel_mem.mpr ⟨own.1,mem⟩,own.2⟩)
  refine ⟨i,ai,ib,hot,?_⟩
  intro u v _ ui iv ul vr
  have f : Free P U U.output u v j := by
    refine ⟨⟨i,ui,iv,mem⟩,?_,?_⟩
    · rcases ul with rfl|z
      · exact clearA
      · exact inactive wt z
    · rcases vr with rfl|z
      · exact clearB
      · exact inactive wt z
  let Q := fun k => Touch P u v (U.input k)
  have z := empty_count (fun k => ¬ Q k) (256*U.w)
    (fun k hk n => n (go step f (routes j (by omega) k (by omega))))
  have c := complement Q (256*U.w)
  change 256 ≤ card Q (256*U.w)
  omega

#print axioms facts
#print axioms original

theorem source {X Y : Block A} {h : Nat} {q : Nat → A} (step : Pass E P)
    (x : X.w = 2*h) (y : Y.w ≤ 2*h) (m : Y ∈ W) (own : Owns Y q)
    (link : Link E h X.input (256*X.w) Y q) :
    Send (fee P W) (Left P X) (hits P q (256*Y.w)) h := by
  intro i j _ a b many
  have h₁ := propagate step m own y link a b many
  unfold Left
  omega

theorem bridge {X Y : Block A} {h : Nat} {q : Nat → A} (step : Pass E P)
    (x : X.w = h) (y : Y.w ≤ 2*h) (m : Y ∈ W) (own : Owns Y q)
    (link : Link E h X.output (256*X.w) Y q) :
    Feed (fee P W) (Right P X) (hits P q (256*Y.w)) h := by
  intro i j _ a b many
  have h₁ := propagate step m own y link a b many
  unfold Right
  omega

theorem interval (tree : Network E U W) (step : Pass E P) :
    Rule (fee P W) (Left P U) (Right P U) U.w := by
  induction tree with
  | leaf wt ok route => exact original step wt ok route
  | @fork h U L R l r hp wt ll rr own left right ua ub ut ab bt ihl ihr =>
    let W := U::(l++r)
    have top : U ∈ W := List.mem_cons_self
    have first := facts left
    have second := facts right
    have lm : L ∈ W := List.mem_cons_of_mem _ (List.mem_append.mpr (.inl first.1))
    have rm : R ∈ W := List.mem_cons_of_mem _ (List.mem_append.mpr (.inr second.1))
    rw [wt]
    rw [ll] at ihl
    rw [rr] at ihr
    apply Band.double hp _ _ (source step wt (Nat.le_of_eq wt) top own.2 ut)
      (source step wt (by omega : L.w ≤ 2*h) lm first.2.1.1 ua)
      (source step wt (by omega : R.w ≤ 2*h) rm second.2.1.1 ub)
      (bridge step ll (by omega : R.w ≤ 2*h) rm second.2.1.1 ab)
      (bridge step rr (Nat.le_of_eq wt) top own.2 bt) ihl ihr
    · intro i
      simp only [W,fee,total,cost_add]
      omega
    · intro i p
      have c := one P top own.1 i
      change fee P W i ≤ _ at p
      unfold Left
      omega

theorem peak (tree : Network E U W) (step : Pass E P) {a b : Nat}
    (ab : a ≤ b) (start : fee P W a = 0) (finish : fee P W b = 0)
    (full : ∀ j < 256*U.w, Touch P a b (U.output j)) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ U.w ≤ fee P W t := by
  let Q := fun j => Touch P a b (U.output j)
  have n := empty_count (fun i => ¬Q i) (256*U.w)
    (fun i hi hn => hn (full i hi))
  have e := complement Q (256*U.w)
  have many : 80*U.w ≤ (Right P U).seen a b := by
    change 80*U.w ≤ card Q (256*U.w)
    omega
  obtain ⟨i,j,⟨ai,ij,jb⟩,hot,_⟩ := interval tree step a b ab (by omega) (by omega) many
  exact ⟨i,ai,Nat.le_trans ij jb,hot i (Nat.le_refl _) ij⟩

#print axioms interval
#print axioms peak

end
end Phase6B.LocalPrice

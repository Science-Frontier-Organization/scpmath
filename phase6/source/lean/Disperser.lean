import Semantic
import Stack
import Guard

/- A finite integer union bound for a bounded-degree two-layer graph.
   All samples are finite lists with their original multiplicities. -/
namespace Phase6B.Disperser
set_option exponentiation.threshold 9000
open Classical Phase6B.Semantic Phase6B.Guard Phase6B.Stack
noncomputable section
variable {X Y : Type}

def upd (n : Nat) (x : X) (f : Nat → X) (i : Nat) := if i=n then x else f i

def vectors (pool : List X) (d : X) : Nat → List (Nat → X)
  | 0 => [fun _ => d]
  | n+1 => pool.flatMap (fun x => (vectors pool d n).map (upd n x))

theorem vlen (pool : List X) (d : X) (n : Nat) :
    (vectors pool d n).length = pool.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vectors,Nat.pow_succ,Nat.mul_comm]
    apply block_len
    exact fun x _ => by rw [List.length_map,ih]

theorem vmem {pool : List X} {d : X} {n : Nat} {f : Nat → X}
    (m : f ∈ vectors pool d n) : ∀ i < n, f i ∈ pool := by
  induction n generalizing f with
  | zero => intro i h; omega
  | succ n ih =>
    obtain ⟨x,hx,k⟩ := List.mem_flatMap.mp m
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp k
    intro i hi
    by_cases eq : i=n
    · simpa [upd,eq] using hx
    · simpa [upd,eq] using ih hf i (by omega)

def Fits (P : Nat → Prop) (F : X → Prop) (n : Nat) (v : Nat → X) :=
  ∀ i < n, P i → F (v i)

theorem fits_upd (P : Nat → Prop) (F : X → Prop) (n : Nat) (x : X) (v : Nat → X) :
    Fits P F (n+1) (upd n x v) ↔ (P n → F x) ∧ Fits P F n v := by
  constructor
  · intro h
    constructor
    · simpa [upd] using h n (by omega)
    intro i hi pi
    simpa [upd,show i≠n by omega] using h i (by omega) pi
  · intro h i hi pi
    by_cases e : i=n
    · subst i
      simpa [upd] using h.1 pi
    · simpa [upd,e] using h.2 i (by omega) pi

theorem select_map (xs : List X) (f : X → Y) (P : Y → Prop) :
    select (xs.map f) P = (select xs (fun x => P (f x))).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,sel_cons,sel_cons,ih]
    by_cases h : P (f x) <;> simp [h]

theorem restrict_vectors (pool : List X) (d : X) (P : Nat → Prop) (F : X → Prop) (n : Nat) :
    (select (vectors pool d (n+1)) (Fits P F (n+1))).length =
    (select pool (fun x => P n → F x)).length *
     (select (vectors pool d n) (Fits P F n)).length := by
  rw [vectors]
  generalize vectors pool d n = prev
  induction pool with
  | nil => simp [select]
  | cons x xs ih =>
    rw [List.flatMap_cons,sel_cons]
    have app (a b : List (Nat → X)) :
        select (a++b) (Fits P F (n+1)) =
        select a (Fits P F (n+1)) ++ select b (Fits P F (n+1)) := List.filter_append _ _
    rw [app,List.length_append,ih,select_map,List.length_map]
    by_cases good : P n → F x
    · have eq : (fun v => Fits P F (n+1) (upd n x v)) = Fits P F n := by
        funext v
        exact propext ((fits_upd P F n x v).trans (and_iff_right good))
      rw [eq,if_pos good,List.length_cons,Nat.succ_mul,Nat.add_comm]
    · have eq : (fun v => Fits P F (n+1) (upd n x v)) = (fun _ => False) := by
        funext v
        simp [fits_upd,good]
      rw [eq,if_neg good]
      simp [select]

theorem filter_power (pool : List X) (d : X) (F : X → Prop) (n : Nat) :
    (select (vectors pool d n) (Fits (fun _ => True) F n)).length =
      (select pool F).length ^ n := by
  induction n with
  | zero => simp [select,vectors,Fits]
  | succ n ih =>
    rw [restrict_vectors,ih,Nat.pow_succ,Nat.mul_comm]
    simp

theorem shrink (pool : List X) (d : X) (P : Nat → Prop) (F : X → Prop)
    (z n : Nat) (small : (select pool F).length * z ≤ pool.length) :
    (select (vectors pool d n) (Fits P F n)).length * z^(card P n) ≤ pool.length^n := by
  induction n with
  | zero => simp [select,vectors,Fits,card]
  | succ n ih =>
    rw [restrict_vectors,card,Nat.pow_succ pool.length,Nat.mul_comm (pool.length^n)]
    by_cases h : P n
    · simp only [h,true_implies,if_true,Nat.pow_succ]
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul small ih)
      ac_rfl
    · have eq : select pool (fun x => P n → F x) = pool := by simp [h,select]
      rw [eq,if_neg h,Nat.add_zero,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ih

#print axioms shrink

theorem card_len (A : Nat → Prop) (w : Nat) :
    (select (List.range w) A).length = card A w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [List.range_succ,card]
    have app (a b : List Nat) : select (a++b) A = select a A ++ select b A :=
      List.filter_append _ _
    rw [app,List.length_append,ih,sel_cons]
    by_cases h : A w <;> simp [h,select]

theorem mask (A : Nat → Prop) (w : Nat) :
    ∃ L ∈ patterns (List.range w), ∀ j < w, j ∈ L ↔ A j := by
  obtain ⟨L,mem,h⟩ := pattern_exists (List.range w) (fun i => decide (A i))
  refine ⟨L,mem,?_⟩
  intro i hi
  have d := h i (List.mem_range.mpr hi)
  have flag := congrArg (fun b : Bool => b=true) d
  simp only [decide_eq_true_eq] at flag
  exact Iff.of_eq flag

theorem card_eq {A B : Nat → Prop} {w : Nat} (h : ∀ i<w, A i ↔ B i) :
    card A w = card B w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [card,ih (fun i hi => h i (by omega)),h w (by omega)]

theorem escape_factor {r t : Nat} (small : t ≤ 63*r) :
    t^(64*130) * 2^130 ≤ (64*r)^(64*130) := by
  have num : 63^64 * 2 ≤ 64^64 := by decide
  have p : t^64 * 2 ≤ (64*r)^64 := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small 64)) ?_
    rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ num
  rw [Nat.pow_mul,Nat.pow_mul (64*r),← Nat.mul_pow]
  exact Nat.pow_le_pow_left p _

def avoids (A : Nat → Prop) := Fits (fun _ => True) (fun x => ¬A x) (64*130)

theorem few {A : Nat → Prop} {r : Nat} (large : r ≤ card A (64*r)) :
    (select (vectors (List.range (64*r)) 0 (64*130)) (avoids A)).length * 2^130 ≤
    (vectors (List.range (64*r)) 0 (64*130)).length := by
  rw [avoids,filter_power,card_len,vlen,List.length_range]
  have := complement A (64*r)
  exact escape_factor (by omega)

def cols (w : Nat) := vectors (List.range w) 0 (64*130)
def samples (w : Nat) := vectors (cols w) (fun _ => 0) w

def Bad (r : Nat) (U V : List Nat) (M : Nat → Nat → Nat) :=
  r ≤ card (fun i => i ∈ U) (64*r) ∧ r ≤ card (fun i => i ∈ V) (64*r) ∧
   Fits (fun j => j ∈ V) (avoids (fun i => i ∈ U)) (64*r) M

theorem bad_bound (r : Nat) (U V : List Nat) :
    (select (samples (64*r)) (Bad r U V)).length * (2^130)^r ≤
      (samples (64*r)).length := by
  by_cases both : r ≤ card (fun i => i ∈ U) (64*r) ∧ r ≤ card (fun i => i ∈ V) (64*r)
  · have eq : Bad r U V = Fits (fun j => j ∈ V) (avoids (fun i => i ∈ U)) (64*r) := by
      funext M
      simp [Bad,both.1,both.2]
    rw [eq,samples,vlen]
    have mono := Nat.pow_le_pow_right (n:=2^130) (by decide) both.2
    exact Nat.le_trans (Nat.mul_le_mul_left _ mono)
      (shrink (cols _) _ _ _ _ _ (few both.1))
  · have eq : Bad r U V = (fun _ => False) := by
      funext M
      exact propext ⟨fun h => both ⟨h.1,h.2.1⟩,False.elim⟩
    have empty (xs : List (Nat → Nat → Nat)) : select xs (fun _ => False)=[] := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [sel_cons,ih]
    rw [eq,empty]
    simp

#print axioms bad_bound

theorem uncovered {A : List X} {I : List Y} {R : Y → X → Prop} {k : Nat}
    (small : I.length < k) (nonempty : 0 < A.length)
    (rare : ∀ i ∈ I, (select A (R i)).length * k ≤ A.length) :
    ∃ x ∈ A, ∀ i ∈ I, ¬R i x := by
  apply Classical.byContradiction
  intro nope
  have covered : ∀ x ∈ A, ∃ i ∈ I, R i x := by
    intro x hx
    apply Classical.byContradiction
    intro h
    exact nope ⟨x,hx,fun i hi hr => h ⟨i,hi,hr⟩⟩
  have c := cover_len A I R (A.length/k) covered
    (fun i hi => (Nat.le_div_iff_mul_le (by omega)).mpr (rare i hi))
  have d := Nat.mul_le_mul_right k c
  rw [Nat.mul_assoc] at d
  have e := Nat.le_trans d (Nat.mul_le_mul_left I.length (Nat.div_mul_le_self _ _))
  rw [Nat.mul_comm A.length] at e
  exact Nat.not_lt_of_ge e (Nat.mul_lt_mul_of_pos_right small nonempty)

def Connect (r : Nat) (M : Nat → Nat → Nat) :=
  ∀ U V : Nat → Prop, r ≤ card U (64*r) → r ≤ card V (64*r) →
  ∃ j < 64*r, V j ∧ ∃ k < 64*130, U (M j k)

theorem disperser {r : Nat} (hr : 0 < r) :
    ∃ M : Nat → Nat → Nat, (∀ j < 64*r, ∀ k < 64*130, M j k < 64*r) ∧ Connect r M := by
  let w := 64*r
  let masks := patterns (List.range w)
  let I := masks.flatMap (fun U => masks.map (fun V => (U,V)))
  have small : I.length < (2^130)^r := by
    have eq : I.length = masks.length*masks.length := by
      apply block_len
      exact fun _ _ => List.length_map _
    have lp : masks.length = 2^w := by rw [show masks=patterns (List.range w) by rfl,
      pattern_count,List.length_range]
    rw [eq,lp,← Nat.pow_add,← Nat.pow_mul]
    have step := Nat.pow_le_pow_right (n:=2) (by decide) (show w+w+1≤130*r by unfold w; omega)
    rw [Nat.pow_succ] at step
    have : 0 < 2^(w+w) := Nat.pow_pos (by decide)
    omega
  have many : 0 < (samples w).length := by
    rw [samples,vlen,cols,vlen,List.length_range]
    exact Nat.pow_pos (Nat.pow_pos (by unfold w; omega))
  obtain ⟨M,m,no⟩ := uncovered (R:=fun p => Bad r p.1 p.2) small many
    (fun p _ => bad_bound r p.1 p.2)
  have rng : ∀ j < 64*r, ∀ k < 64*130, M j k < 64*r := by
    intro j hj k hk
    exact List.mem_range.mp (vmem (vmem m j hj) k hk)
  refine ⟨M,rng,?_⟩
  intro U V hU hV
  obtain ⟨L,l,eqL⟩ := mask U w
  obtain ⟨R,h,eqR⟩ := mask V w
  have pair : (L,R) ∈ I :=
    List.mem_flatMap.mpr ⟨L,l,List.mem_map.mpr ⟨R,h,rfl⟩⟩
  apply Classical.byContradiction
  intro miss
  apply no (L,R) pair
  refine ⟨?_,?_,?_⟩
  · exact (card_eq eqL).symm ▸ hU
  · exact (card_eq eqR).symm ▸ hV
  intro j hj v k hk _ u
  exact miss ⟨j,hj,(eqR j hj).mp v,k,hk,(eqL _ (rng j hj k hk)).mp u⟩

#print axioms disperser

end
end Phase6B.Disperser

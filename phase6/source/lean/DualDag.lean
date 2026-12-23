import Std

/- Finite differences for a list of monomials, followed by the two
   four-layer dual examples. A variable set to true deletes an arc. -/
namespace Phase6B.DualDag
open Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Word := Nat → Bool
def changeAt (x : Word) (i : Nat) (b : Bool) : Word := fun j => if j = i then b else x j
def diff : List Nat → (Word → Int) → Word → Int
  | [], f, x => f x
  | i :: t, f, x =>
    diff t f (changeAt x i true) - diff t f (changeAt x i false)
def coeff (f : Word → Int) (L : List Nat) := diff L f (fun _ => false)

def mono (B : List Nat) (x : Word) : Int := if B.all x then 1 else 0
def hits (B L : List Nat) (x : Word) :=
  (∀ i ∈ L, i ∈ B) ∧ ∀ j ∈ B, j ∉ L → x j = true

theorem diff_mono (B L : List Nat) (nd : L.Nodup) (x : Word) :
    diff L (mono B) x = if hits B L x then 1 else 0 := by
  induction L generalizing x with
  | nil => simp [diff, mono, hits, List.all_eq_true]
  | cons i t ih =>
    obtain ⟨fresh, ht⟩ := List.nodup_cons.mp nd
    rw [diff, ih ht, ih ht]
    by_cases hi : i ∈ B
    · have no : ¬ hits B t (changeAt x i false) := by
        intro h
        have hf := h.2 i hi fresh
        simp [changeAt] at hf
      have yes : hits B t (changeAt x i true) ↔ hits B (i :: t) x := by
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · simpa [hi] using h.1
          · intro j hj nj
            have hn : j ≠ i ∧ j ∉ t := by simpa using nj
            simpa [changeAt, hn.1] using h.2 j hj hn.2
        · intro h
          refine ⟨fun j hj => h.1 j (by simp [hj]), ?_⟩
          intro j hj nj
          by_cases e : j = i
          · simp [e, changeAt]
          · simpa [changeAt, e] using h.2 j hj (by simp [e,nj])
      simp [no, yes]
    · have no : ¬ hits B (i :: t) x := fun h => hi (h.1 i (by simp))
      have eq (b : Bool) : hits B t (changeAt x i b) ↔ hits B t x := by
        have sub (j : Nat) (hj : j ∈ B) : changeAt x i b j = x j := by
          have ne : j ≠ i := fun h => hi (h ▸ hj)
          simp [changeAt,ne]
        exact ⟨fun h => ⟨h.1, fun j hj nj => (sub j hj).symm.trans (h.2 j hj nj)⟩,
          fun h => ⟨h.1, fun j hj nj => (sub j hj).trans (h.2 j hj nj)⟩⟩
      simp [no, eq]

theorem diff_add (L : List Nat) (f g : Word → Int) (k : Int) (x : Word) :
    diff L (fun y => k * f y + g y) x = k * diff L f x + diff L g x := by
  induction L generalizing x with
  | nil => rfl
  | cons i t ih =>
    simp only [diff, ih, Int.mul_sub]
    omega

abbrev Poly := List (List Nat × Int)
def polynomial : Poly → Word → Int
  | [], _ => 0
  | (B,k) :: t, x => k * mono B x + polynomial t x
def collect (L : List Nat) : Poly → Int
  | [] => 0
  | (B,k) :: t => (if ∀ i, i ∈ B ↔ i ∈ L then k else 0) + collect L t

theorem extract (P : Poly) (L : List Nat) (nd : L.Nodup) :
    coeff (polynomial P) L = collect L P := by
  induction P with
  | nil =>
    have base (x : Word) : diff L (polynomial []) x = 0 := by
      clear nd
      induction L generalizing x with
      | nil => rfl
      | cons i t ih => simp [diff, ih]
    exact base _
  | cons a t ih =>
    obtain ⟨B,k⟩ := a
    have h : hits B L (fun _ => false) ↔ (∀ i, i ∈ B ↔ i ∈ L) := by
      simp only [hits, Bool.false_eq_true]
      constructor
      · intro h i
        exact ⟨fun hi => byContradiction (h.2 i hi), h.1 i⟩
      · intro h
        exact ⟨fun i hi => (h i).mpr hi, fun j hj nj => nj ((h j).mp hj)⟩
    have e : polynomial ((B,k) :: t) = fun y => k * mono B y + polynomial t y := rfl
    rw [e, coeff, diff_add, diff_mono _ _ nd, collect]
    unfold coeff at ih
    rw [ih]
    by_cases s : ∀ i, i ∈ B ↔ i ∈ L <;> simp [h,s]

#print axioms extract

/- Each triple lists the deleted arcs that stop one s-A-B-t path.
   The shared outer arcs have IDs 0 to 5 (cycle) or 0 to 7 (tree).
   Each middle arc occurs just once. -/
def dual (paths : List (Nat × Nat × Nat)) (x : Word) : Int :=
  if paths.all (fun (a,e,b) => x a || x e || x b) then 1 else 0
def cycle := dual [(0,6,4),(0,7,5),(1,8,3),(1,9,5),(2,10,3),(2,11,4)]
def tree := dual [(0,8,4),(0,9,5),(0,10,6),(1,11,4),(1,12,7),(2,13,5),(3,14,6)]
theorem magnitude_two : coeff cycle [0,1,2,3,4,5] = 2 := by decide +kernel

def ofList (L : List Nat) : Word := fun i => L.contains i
def X := ofList [0,1,5,6]
def Y := ofList [4,5,6,7]
def Z := ofList [0,1,4,5,6,7]
def U := ofList [0,1,2,4,5,6,7]
def V := ofList [0,1,3,4,5,6,7]
def support (S : Word) := (List.range 15).filter S
def value (S : Word) := coeff tree (support S)
theorem values :
    value X = 1 ∧ value Y = 1 ∧ value Z = 0 ∧ value U = 1 ∧ value V = 1 := by
  decide +kernel

#print axioms magnitude_two
#print axioms values

def InOrder (S : Word) :=
  (∀ i, S i = true → i < 15) ∧ (support S = [] ∨ value S ≠ 0)
def sub (S T : Word) := ∀ i, S i = true → T i = true
def upper (J : Word) := InOrder J ∧ sub X J ∧ sub Y J

theorem no_join : InOrder X ∧ InOrder Y ∧
    ¬ ∃ J : Word, upper J ∧ ∀ K : Word, upper K → sub J K := by
  obtain ⟨vx,vy,vz,vu,vv⟩ := values
  have hx : InOrder X := by
    refine ⟨?_, Or.inr (by omega)⟩
    intro i hi
    simp [X, ofList] at hi
    omega
  have hy : InOrder Y := by
    refine ⟨?_, Or.inr (by omega)⟩
    intro i hi
    simp [Y, ofList] at hi
    omega
  have hu : upper U := by
    refine ⟨⟨?_, Or.inr (by omega)⟩, ?_, ?_⟩ <;>
      intro i hi <;> simp [X,Y,U,ofList] at hi ⊢ <;> omega
  have hv : upper V := by
    refine ⟨⟨?_, Or.inr (by omega)⟩, ?_, ?_⟩ <;>
      intro i hi <;> simp [X,Y,V,ofList] at hi ⊢ <;> omega
  refine ⟨hx,hy,?_⟩
  rintro ⟨J, h, least⟩
  have eq : J = Z := by
    funext i
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hi
      have u := least U hu i hi
      have v := least V hv i hi
      simp [Z,U,V,ofList] at u v ⊢
      omega
    · intro hi
      have hz : X i = true ∨ Y i = true := by
        simp [X,Y,Z,ofList] at hi ⊢
        omega
      exact hz.elim (h.2.1 i) (h.2.2 i)
  subst J
  exact h.1.2.elim (by decide) (fun ne => ne vz)

#print axioms no_join

def onPoly (P : Poly) (S : Word) :=
  (∀ i, S i = true → i < 15) ∧ (support S = [] ∨ collect (support S) P ≠ 0)

theorem nonunit (P : Poly) (e : polynomial P = cycle) :
    collect [0,1,2,3,4,5] P = 2 := by
  rw [← extract _ _ (by decide), e, magnitude_two]

theorem no_join_poly (P : Poly) (e : polynomial P = tree) :
    onPoly P X ∧ onPoly P Y ∧
    ¬ ∃ J : Word, (onPoly P J ∧ sub X J ∧ sub Y J) ∧
      ∀ K : Word, (onPoly P K ∧ sub X K ∧ sub Y K) → sub J K := by
  have eq : onPoly P = InOrder := by
    funext S
    have nd : (support S).Nodup := List.filter_sublist.nodup List.nodup_range
    unfold onPoly InOrder value
    rw [← extract _ _ nd, e]
  rw [eq]
  exact no_join

#print axioms nonunit
#print axioms no_join_poly

/- Existence, without an interpolation hypothesis: a clause multiplies the
   old function by 1 - (1-x_a)(1-x_e)(1-x_b). -/
def signed (B : List Nat) : Poly → Poly
  | [] => []
  | (A,k) :: t => (B ++ A,-k) :: signed B t
def missVar (i : Nat) (P : Poly) := P ++ signed [i] P

theorem concat (P Q : Poly) (x : Word) :
    polynomial (P ++ Q) x = polynomial P x + polynomial Q x := by
  induction P with
  | nil => simp [polynomial]
  | cons a t ih =>
    obtain ⟨B,k⟩ := a
    simp [polynomial, ih, Int.add_assoc]

theorem signed_eq (B : List Nat) (P : Poly) (x : Word) :
    polynomial (signed B P) x = if B.all x then -polynomial P x else 0 := by
  induction P with
  | nil => simp [signed,polynomial]
  | cons a t ih =>
    obtain ⟨A,k⟩ := a
    cases hb : B.all x <;> cases ha : A.all x <;>
      simp [polynomial,signed,mono,List.all_append,ha,hb,ih] <;> omega

theorem missVar_eq (i : Nat) (P : Poly) (x : Word) :
    polynomial (missVar i P) x = if x i then 0 else polynomial P x := by
  rw [missVar,concat,signed_eq]
  cases h : x i <;> simp [h] <;> omega

def expand : List (Nat × Nat × Nat) → Poly
  | [] => [([],1)]
  | (a,e,b) :: t =>
    expand t ++ signed [] (missVar a (missVar e (missVar b (expand t))))

theorem realizes (paths : List (Nat × Nat × Nat)) :
    polynomial (expand paths) = dual paths := by
  funext x
  induction paths with
  | nil => simp [expand,polynomial,mono,dual]
  | cons p t ih =>
    obtain ⟨a,e,b⟩ := p
    rw [expand,concat,signed_eq,missVar_eq,missVar_eq,missVar_eq,ih]
    cases ha : x a <;> cases he : x e <;> cases hb : x b <;>
      simp [dual,ha,he,hb] <;> omega

theorem certificates :
    (∃ P, polynomial P = cycle ∧ collect [0,1,2,3,4,5] P = 2) ∧
    (∃ P, polynomial P = tree ∧ onPoly P X ∧ onPoly P Y ∧
      ¬ ∃ J : Word, (onPoly P J ∧ sub X J ∧ sub Y J) ∧
        ∀ K : Word, (onPoly P K ∧ sub X K ∧ sub Y K) → sub J K) := by
  have hC : ∃ P, polynomial P = cycle := ⟨_, realizes _⟩
  have hT : ∃ P, polynomial P = tree := ⟨_, realizes _⟩
  obtain ⟨P,eP⟩ := hC
  obtain ⟨Q,eQ⟩ := hT
  exact ⟨⟨P,eP,nonunit P eP⟩,⟨Q,eQ,no_join_poly Q eQ⟩⟩

#print axioms realizes
#print axioms certificates

end
end Phase6B.DualDag

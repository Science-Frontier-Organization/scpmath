import Std

namespace Phase6B.Project
variable {I D : Type}

/- Any fixed graph induces this collection of positive and negative supports
   of walks, after constant-zero edges have been removed. -/
structure Walk (I D : Type) where
  pos : I → D → Prop
  neg : I → D → Prop

def ok (w : Walk I D) (y : I → D → Prop) :=
  (∀ i j, w.pos i j → y i j) ∧ (∀ i j, w.neg i j → ¬y i j)

def sparse (x : I → Prop) (J : I → D) (i : I) (j : D) :=
  x i ∧ j = J i

def clear (x Z : I → Prop) (i : I) := x i ∧ ¬ Z i

def live (w : Walk I D) (x : I → Prop) (J : I → D) (Z : I → Prop) :=
  (∀ i j, w.pos i j → x i ∧ j = J i ∧ ¬ Z i) ∧
  (∀ i, w.neg i (J i) → Z i)

theorem reveal {x : I → Prop} {J K : I → D}
    (h : ∀ i, x i → J i = K i) (i : I) (j : D) :
    sparse x J i j ↔ sparse x K i j := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,b.trans (h i a)⟩
  · rintro ⟨a,b⟩
    exact ⟨a,b.trans (h i a).symm⟩

theorem live_sound {w : Walk I D} {x Z : I → Prop} {J : I → D}
    (h : live w x J Z) : ok w (sparse (clear x Z) J) := by
  constructor
  · intro i j hp
    obtain ⟨hx,hj,hz⟩ := h.1 i j hp
    exact ⟨⟨hx,hz⟩,hj⟩
  · intro i j hn hs
    exact hs.1.2 (h.2 i (hs.2 ▸ hn))

theorem selected_neg_zero {w : Walk I D} {x : I → Prop} {J : I → D}
    (h : ok w (sparse x J)) {i : I} (hn : w.neg i (J i)) : ¬x i :=
  fun hx => h.2 i (J i) hn ⟨hx,rfl⟩

theorem repair {w : Walk I D} {x : I → Prop} {J : I → D}
    (h : ok w (sparse x J)) : live w x J (fun i => w.neg i (J i)) := by
  constructor
  · intro i j hp
    have hx := h.1 i j hp
    exact ⟨hx.1,hx.2,fun hn => selected_neg_zero h hn hx.1⟩
  · exact fun _ hn => hn

def accepts (B : Walk I D → Prop) (y : I → D → Prop) := ∃ w, B w ∧ ok w y
def projected (B : Walk I D → Prop) (allowed : (I → Prop) → Prop)
    (J : I → D) (x : I → Prop) := ∃ Z w, allowed Z ∧ B w ∧ live w x J Z

theorem monotone_projected {B : Walk I D → Prop} {allowed : (I → Prop) → Prop}
    {J : I → D} {x x' : I → Prop} (sub : ∀ i, x i → x' i)
    (h : projected B allowed J x) : projected B allowed J x' := by
  obtain ⟨Z,w,ha,hb,hp,hn⟩ := h
  refine ⟨Z,w,ha,hb,?_,hn⟩
  intro i j hi
  exact ⟨sub i (hp i j hi).1,(hp i j hi).2⟩

theorem local_sound {B : Walk I D → Prop} {allowed : (I → Prop) → Prop}
    {J : I → D} {x : I → Prop}
    (rej : ∀ Z, allowed Z → ¬accepts B (sparse (clear x Z) J)) :
    ¬projected B allowed J x := by
  rintro ⟨Z,w,ha,hb,hw⟩
  exact rej Z ha ⟨w,hb,live_sound hw⟩

theorem sound {B : Walk I D → Prop} {allowed : (I → Prop) → Prop}
    {f : (I → Prop) → Prop} {J : I → D} {x : I → Prop}
    (mono : ∀ a b : I → Prop, (∀ i, a i → b i) → f a → f b)
    (rel : ∀ a, accepts B (sparse a J) → f a)
    (h : projected B allowed J x) : f x := by
  obtain ⟨Z,w,_,hb,hw⟩ := h
  exact mono (clear x Z) x (fun _ hi => hi.1) (rel _ ⟨w,hb,live_sound hw⟩)

/- A row is a list with one Boolean per position of an all-zero block.
   True means this position occurs negatively, irrespective of repetitions.
   The list of hit counts has one element per choice, with multiplicity. -/
abbrev Row := List Bool
def hit (b : Bool) : Nat := if b then 1 else 0
def weight (rows : List Row) : Nat := (rows.map (fun r => (r.map hit).sum)).sum
def counts : List Row → List Nat
  | [] => [0]
  | r :: rs => r.flatMap (fun b => (counts rs).map (fun a => hit b + a))

theorem shift (a : Nat) (xs : List Nat) :
    (xs.map (fun x => a + x)).sum = a * xs.length + xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons,
      Nat.mul_add, Nat.mul_one]; omega

theorem sum_app (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem count_row (r : Row) (xs : List Nat) :
    let ys := r.flatMap (fun b => xs.map (fun a => hit b + a))
    ys.length = r.length * xs.length ∧
    ys.sum = (r.map hit).sum * xs.length + r.length * xs.sum := by
  induction r with
  | nil => simp
  | cons b r ih =>
    dsimp only at *
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      sum_app, List.map_cons, List.sum_cons, shift, ih.1, ih.2,
      Nat.add_mul, Nat.one_mul]
    omega

theorem totals {d : Nat} (rs : List Row) (width : ∀ r ∈ rs, r.length = d) :
    (counts rs).length = d ^ rs.length ∧
    d * (counts rs).sum = weight rs * (counts rs).length := by
  induction rs with
  | nil => simp [counts, weight]
  | cons r rs ih =>
    have hw := width r (by simp)
    have recH := ih (fun u hu => width u (by simp [hu]))
    have hc := count_row r (counts rs)
    have hwt : weight (r :: rs) = (r.map hit).sum + weight rs := by simp [weight]
    constructor
    · simp [counts, hc.1, hw, recH.1, Nat.pow_succ, Nat.mul_comm]
    · rw [counts, hc.2, hc.1, hw, hwt, Nat.mul_add, recH.2, Nat.add_mul]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem markov (q : Nat) (xs : List Nat) :
    (q+1) * (xs.filter (fun y => decide (q < y))).length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
    by_cases hy : q < y
    · simp [hy, Nat.mul_add]; omega
    · simp [hy]; omega

theorem half_survive {d q : Nat} (hd : 0 < d) (rs : List Row)
    (width : ∀ r ∈ rs, r.length = d)
    (low : 2 * weight rs ≤ d * (q+1)) :
    2 * ((counts rs).filter (fun y => decide (q < y))).length ≤ (counts rs).length := by
  let k := ((counts rs).filter (fun y => decide (q < y))).length
  have step : d * (q+1) * (2*k) ≤ d * (q+1) * (counts rs).length := by
    calc
      _ = 2 * (d * ((q+1) * k)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 2 * (d * (counts rs).sum) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (markov q (counts rs)))
      _ = 2 * weight rs * (counts rs).length := by rw [(totals rs width).2, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ low
  exact Nat.le_of_mul_le_mul_left step (Nat.mul_pos hd (Nat.succ_pos q))

theorem basic {d : Nat} (rs : List Row) (width : ∀ r ∈ rs, r.length = d)
    (low : weight rs < d) :
    (counts rs).length ≤
      d * ((counts rs).length - ((counts rs).filter (fun y => decide (0 < y))).length) := by
  let m := (counts rs).length
  let k := ((counts rs).filter (fun y => decide (0 < y))).length
  have hmk : k ≤ (counts rs).sum := by
    simpa [k] using (markov 0 (counts rs))
  have f : d * k ≤ weight rs * m :=
    Nat.le_trans (Nat.mul_le_mul_left d hmk) (Nat.le_of_eq (totals rs width).2)
  have e : weight rs * m + m ≤ d * m := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ low
  change m ≤ d * (m - k)
  rw [Nat.mul_sub]
  omega

#print axioms basic
#print axioms reveal
#print axioms live_sound
#print axioms selected_neg_zero
#print axioms repair
#print axioms monotone_projected
#print axioms local_sound
#print axioms sound
#print axioms totals
#print axioms markov
#print axioms half_survive
end Phase6B.Project

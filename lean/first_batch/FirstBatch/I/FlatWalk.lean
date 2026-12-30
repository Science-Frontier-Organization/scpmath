import FirstBatch.I.FlatCount

/-! # I, §§2 and 5 — walk semantics and distinct rereads of ordinary data positions -/

namespace FirstBatch.I.Flat
open Phase6B Phase6B.Semantic Phase6B.Boolean Phase6B.Ports Phase6B.Explicit
open Phase6B.Segments Phase6B.Eight Phase6B.Frequency Phase7B
noncomputable section

variable {m l d n u p k : ℕ} {Q : Type}

/-- The interval of data positions on a tape with zero-based addressing. -/
def isData (m : ℕ) (i : Fin n) := 0 < i.val ∧ i.val ≤ m

/-- Count coordinates, regardless of the number of excess tests at any one position. -/
def rereads (m : ℕ) (t : List (Fin n)) :=
  Nat.card {i : Fin n // isData m i ∧ 2 ≤ hits i t}

def Budget (m : ℕ) (G : Graph (Fin n) Q) (k : ℕ) (x : Tape n) :=
  ∃ t, Reads G x G.start t G.finish ∧ rereads m t ≤ k

def Once (m : ℕ) (G : Graph (Fin n) Q) (x : Tape n) :=
  ∃ t, Reads G x G.start t G.finish ∧ ∀ i, isData m i → hits i t ≤ 1

theorem rereads_zero (m : ℕ) (t : List (Fin n)) :
    rereads m t = 0 ↔ ∀ i, isData m i → hits i t ≤ 1 := by
  have h : rereads m t = ((repeated t).filter fun i => decide (0 < i.val ∧ i.val ≤ m)).length :=
    list_card _ _ ((repeated_nd t).filter _) (by
      intro i
      simp only [List.mem_filter,decide_eq_true_eq,twice,isData,and_comm])
  rw [h,List.length_eq_zero_iff,List.filter_eq_nil_iff]
  simp only [twice,decide_eq_true_eq,isData]
  constructor
  · intro b i hi
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun c => b i c hi))
  · intro b i h2 hi
    exact Nat.not_le_of_lt (Nat.lt_succ_of_le (b i hi)) h2

theorem budget_zero (m : ℕ) (G : Graph (Fin n) Q) (x : Tape n) :
    Budget m G 0 x ↔ Once m G x := by
  simp only [Budget,Once,Nat.le_zero,rereads_zero]

theorem from_noRepeat {G : Graph (Fin n) Q} {x : Tape n} (h : NoRepeat G x) :
    Once m G x := by
  obtain ⟨t,r,nd⟩ := h
  refine ⟨t,r,fun i _ => Nat.le_of_lt_succ (Nat.lt_of_not_ge fun b => ?_)⟩
  have c : repeated t = [] := List.length_eq_zero_iff.mp ((zero_cost t).mpr nd)
  have e := (twice i t).mpr b
  simp [c] at e

theorem number_data (e : lengthN u p = n) (a : Inputs u p) :
    isData (width u) (number e a) ↔ ∃ i, a = .source i := by
  change (0 < addr a ∧ addr a ≤ width u) ↔ _
  cases a <;> simp [addr] <;> omega

open Classical in
private theorem hits_cons {A : Type} (i j : A) (t : List A) :
    hits i (j::t) = hits i t + if j=i then 1 else 0 := by
  classical
  simp [hits,List.countP_cons]

theorem hits_number (e : lengthN u p = n) (i : Fin (width u)) (t : List (Inputs u p)) :
    hits (number e (.source i)) (t.map (number e)) = hits i (t.filterMap plain) := by
  classical
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,hits_cons,ih]
    have h : number e a = number e (.source i) ↔ a = .source i := (positions e).injective.eq_iff
    cases a <;> simp [h,plain,hits_cons]

theorem rereads_number (e : lengthN u p = n) (t : List (Inputs u p)) :
    rereads (width u) (t.map (number e)) = cost (t.filterMap plain) := by
  let g : Fin (width u) → Fin n := fun i => number e (.source i)
  have inj : Function.Injective g := fun _ _ h => Port.source.inj (num_inj e _ _ h)
  have h : ∀ j, j ∈ (repeated (t.filterMap plain)).map g ↔
      isData (width u) j ∧ 2 ≤ hits j (t.map (number e)) := by
    intro j
    obtain ⟨a,rfl⟩ := num_onto e j
    rw [number_data,List.mem_map]
    constructor
    · rintro ⟨i,h,b⟩
      have c : a = .source i := (num_inj e _ _ b).symm
      refine ⟨⟨i,c⟩,?_⟩
      rw [c,hits_number]
      exact (twice ..).mp h
    · rintro ⟨⟨i,rfl⟩,b⟩
      rw [hits_number] at b
      exact ⟨i,(twice ..).mpr b,rfl⟩
  exact (list_card _ _ ((repeated_nd _).map inj) h).trans (List.length_map g)

theorem rereads_decode (e : lengthN u p = n) (t : List (Fin n)) :
    cost ((t.map (decode e)).filterMap plain) = rereads (width u) t := by
  rw [← rereads_number e,List.map_map]
  have h : number e ∘ decode e = id := funext (code_back e)
  rw [h,List.map_id]

theorem reliable_relabel (hn : 2*step+1 ≤ n) (hp : p < step) (e : lengthN u p = n)
    (G : Graph (Fin n) Q) : Reliable G (f n) ↔ Reliable (relabel e G) target := by
  rw [reliable_iff,reliable_iff]
  constructor
  · exact fun h w _ r => (binary_iff hn hp e w).mp (h _ _ (replay r))
  · intro h x t r
    exact (target_iff hn hp e x).mpr (h _ _ (translate (e := e) (G := G)
      (w := asPorts u p x) (t := t) (by rwa [flatten])))

theorem budget_relabel (e : lengthN u p = n) (G : Graph (Fin n) Q)
    (k : ℕ) (w : Word (Inputs u p)) :
    Budget (width u) G k (wordOf e w) ↔ DataBudget (relabel e G) k w := by
  constructor
  · rintro ⟨t,r,c⟩
    exact ⟨_,translate r,by rwa [rereads_decode]⟩
  · rintro ⟨t,r,c⟩
    exact ⟨_,replay r,by rwa [rereads_number]⟩

theorem once_relabel (e : lengthN u p = n) (G : Graph (Fin n) Q) (w : Word (Inputs u p)) :
    Once (width u) G (wordOf e w) ↔ OnceData (relabel e G) w := by
  rw [←budget_zero,budget_relabel,data_zero]

def X (G : Graph (Fin n) Q) :=
  Nat.card {x : Tape n // f n x ∧ Once (width (units n)) G x}

def Xk (G : Graph (Fin n) Q) (k : ℕ) :=
  Nat.card {x : Tape n // f n x ∧ Budget (width (units n)) G k x}

theorem Xk_zero (G : Graph (Fin n) Q) : Xk G 0 = X G := by
  unfold Xk X
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => and_congr_right' (budget_zero _ G x))

theorem Xk_eq_select (hn : 2*step+1 ≤ n) (hp : p < step) (e : lengthN u p = n)
    (G : Graph (Fin n) Q) (k : ℕ) :
    Xk G k = (select (domain u p) (DataBudget (relabel e G) k)).length := by
  unfold Xk
  rw [(quotient hp e).1]
  refine (flat_card e _ (fun w => target w ∧ DataBudget (relabel e G) k w)
    (fun w => and_congr (binary_iff hn hp e w) (budget_relabel e G k w))).trans ?_
  apply list_card _ _ (sel_nd (positive_nd ..) _)
  intro w
  exact sel_mem.trans (and_congr_left' (positive_iff w))

theorem X_eq_select (hn : 2*step+1 ≤ n) (hp : p < step) (e : lengthN u p = n)
    (G : Graph (Fin n) Q) :
    X G = (select (domain u p) (OnceData (relabel e G))).length := by
  rw [← Xk_zero,Xk_eq_select hn hp e]
  exact congrArg (fun P => (select (domain u p) P).length)
    (funext fun w => propext (data_zero _ w))

end
end FirstBatch.I.Flat

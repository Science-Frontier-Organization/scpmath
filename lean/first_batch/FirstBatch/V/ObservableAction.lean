import FirstBatch.V.ObservableRun

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

namespace Online
open scoped Classical

/-! A single natural number encodes the entire decision at one tick.
0 means idle, i+1 requests one unit of work on case i. -/
def request (n m : Effort) : ℕ → Prop
  | 0 => ∀ i, m i ≤ n i
  | i+1 => n i < m i

lemma available (n m : Effort) : ∃ a, request n m a := by
  by_cases h : ∀ i, m i ≤ n i
  · exact ⟨0,h⟩
  push_neg at h
  obtain ⟨i,a⟩ := h
  exact ⟨i+1,a⟩

def action (n m : Effort) : ℕ := Nat.find (available n m)

lemma action_meas {n m : α → Effort} (h : Measurable n) (g : Measurable m) :
    Measurable fun x => action (n x) (m x) := by
  apply measurable_find (p := fun x => request (n x) (m x))
  intro a
  cases a with
  | zero =>
    simp only [request,Set.setOf_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le ((measurable_pi_apply i).comp g) ((measurable_pi_apply i).comp h)
  | succ i =>
    exact measurableSet_lt ((measurable_pi_apply i).comp h) ((measurable_pi_apply i).comp g)

def increment (n : Effort) (a : ℕ) : Effort := fun i =>
  if a = i+1 then n i+1 else n i

lemma increments {n m : Effort} (mono : ∀ i, n i ≤ m i)
    (unit : ∀ k, (∑ i ∈ range k, m i) ≤ (∑ i ∈ range k, n i)+1) (s : Finset ℕ) :
    (∑ i ∈ s, (m i-n i)) ≤ 1 := by
  obtain ⟨k,e⟩ := exists_nat_subset_range s
  apply (sum_le_sum_of_subset_of_nonneg e (by intros; exact Nat.zero_le _)).trans
  have a := unit k
  have b : (∑ i ∈ range k, (m i-n i)) + (∑ i ∈ range k, n i) = ∑ i ∈ range k, m i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (mono i)
  omega

theorem increment_action {n m : Effort} (mono : ∀ i, n i ≤ m i)
    (unit : ∀ k, (∑ i ∈ range k, m i) ≤ (∑ i ∈ range k, n i)+1) :
    increment n (action n m) = m := by
  have hr : request n m (action n m) := Nat.find_spec (available n m)
  funext i
  have a := mono i
  cases e : action n m with
  | zero =>
    rw [e] at hr
    exact (if_neg (by omega : (0:ℕ) ≠ i+1)).trans (a.antisymm (hr i))
  | succ j =>
    rw [e] at hr
    change n j < m j at hr
    by_cases g : i = j
    · subst j
      have b := increments mono unit {i}
      rw [sum_singleton] at b
      simp only [increment,if_true]
      omega
    · have b := increments mono unit {i,j}
      rw [sum_pair g] at b
      simp only [increment,if_neg (by omega : j+1 ≠ i+1)]
      omega

namespace Rule
variable (r : Rule) {D : Cap}

def decideAt (t : ℕ) (s : Effort × Path) := action s.1 (r.next t s.2)

theorem decision_meas (t : ℕ) : Measurable (r.decideAt t) :=
  action_meas measurable_fst ((r.meas_next t).comp measurable_snd)

def chooseAt (w : Path) (t : ℕ) := r.decideAt t (r.run w t,r.read t w)

lemma update (h : r.Legal D) (w : Path) (t : ℕ) :
    increment (r.run w t) (r.chooseAt w t) = r.run w (t+1) :=
  increment_action (fun i => h.mono w i (Nat.le_succ t)) (h.unit w t)

lemma fresh (h : r.Legal D) {w : Path} {i t : ℕ} (e : r.chooseAt w t = i+1) :
    ¬hit (time w i) (r.run w t i) ∧ r.run w (t+1) i = r.run w t i+1 := by
  have a := congrFun (r.update h w t) i
  rw [e,increment,if_pos rfl] at a
  refine ⟨fun g => ?_,a.symm⟩
  have z := congrFun (h.stop w (t+1)) i
  rw [paid,billed,if_pos (show hit (time w i) (r.run w (t+1) i) from
    ⟨g.1,g.2.trans (h.mono w i (Nat.le_succ _))⟩)] at z
  have := g.2
  omega

#print axioms update
#print axioms fresh
end Rule
end Online

end
end FirstBatch.V

import FirstBatch.VI.HeadPacked

/-!
# VI §8.2. Choosing an applicable row in a fixed finite table

The choice register counts only matching rows. A deterministic machine
can therefore use zero at every step, even when many rows precede its
enabled transition. An unavailable index returns the rejecting code 2.
-/

namespace FirstBatch.VI.Textbook.TM
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift
open Classical
noncomputable section

namespace Arithmetic

variable {α : Type} {a : α} {rs : List α} {p : α → Prop} {k : α → ℕ} {j : ℕ}

def select (p : α → Prop) (k : α → ℕ) : List α → ℕ → ℕ
  | [], _ => 2
  | a::rs, j =>
    if p a then (if j = 0 then k a else select p k rs (j-1))
    else select p k rs j

lemma selected (h : select p k rs j ≠ 2) :
    ∃ a ∈ rs, p a ∧ select p k rs j = k a := by
  induction rs generalizing j with
  | nil => exact (h rfl).elim
  | cons a rs ih =>
    rw [select] at h ⊢
    by_cases u : p a
    · rw [if_pos u] at h ⊢
      by_cases z : j = 0
      · exact ⟨a, List.mem_cons_self, u, if_pos z⟩
      rw [if_neg z] at h ⊢
      obtain ⟨b,hb,l,e⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, l, e⟩
    rw [if_neg u] at h ⊢
    obtain ⟨b,hb,l,e⟩ := ih h
    exact ⟨b, List.mem_cons_of_mem _ hb, l, e⟩

lemma select_all (ha : a ∈ rs) (hp : p a) (k : α → ℕ) :
    ∃ j, j < rs.length ∧ select p k rs j = k a := by
  induction rs with
  | nil => contradiction
  | cons b rs ih =>
    rcases List.mem_cons.mp ha with rfl|h
    · exact ⟨0, Nat.succ_pos _, by simp [select, hp]⟩
    obtain ⟨j,hj,e⟩ := ih h
    by_cases u : p b
    · exact ⟨j+1, Nat.succ_lt_succ hj, by simp [select,u,e]⟩
    exact ⟨j, Nat.lt_succ_of_lt hj, by simp [select,u,e]⟩

lemma select_first (ha : a ∈ rs) (hp : p a) (k : α → ℕ) :
    ∃ b ∈ rs, p b ∧ select p k rs 0 = k b := by
  induction rs with
  | nil => contradiction
  | cons b rs ih =>
    by_cases u : p b
    · exact ⟨b, List.mem_cons_self, u, by simp [select,u]⟩
    obtain ⟨c,hc,l,e⟩ := ih ((List.mem_cons.mp ha).resolve_left (by rintro rfl; contradiction))
    exact ⟨c, List.mem_cons_of_mem _ hc, l, by simp [select,u,e]⟩

lemma select_num {p : Env → α → Prop} {k : Env → α → ℕ} {j : Env → ℕ}
    (hp : ∀ b, Pred (fun a => p a b)) (hk : ∀ b, Num (fun a => k a b))
    (rs : List α) (hj : Num j) :
    Num (fun a => select (p a) (k a) rs (j a)) := by
  induction rs generalizing j with
  | nil => exact Num.k 2
  | cons b rs ih =>
    simp only [select]
    exact (hp b).pick ((hj.eq (Num.k 0)).pick (hk b) (ih (hj.sub (Num.k 1)))) (ih hj)

end Arithmetic
end
end FirstBatch.VI.Textbook.TM

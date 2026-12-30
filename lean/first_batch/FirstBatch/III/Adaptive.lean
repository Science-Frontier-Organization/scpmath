import FirstBatch.III.Samples
import FirstBatch.III.Partial

/-! # Adaptive queries and coarser public information

A tree may interleave the observations of several independent units and may
read the same coordinate more than once. A pathwise restriction on the set of
distinct coordinates read from each unit suffices. -/

noncomputable section
open Finset
namespace FirstBatch.III
variable {m d : ℕ} {Y : Type}

abbrev Data (m d : ℕ) := Fin m → Word d

inductive Tree (m d : ℕ) (Y : Type) where
  | leaf : Y → Tree m d Y
  | read : Fin m → Fin d → (Bit → Tree m d Y) → Tree m d Y

namespace Tree

def run : Tree m d Y → Data m d → Y
  | .leaf y, _ => y
  | .read r i next, x => (next (x r i)).run x

def seen : Tree m d Y → Data m d → Finset (Fin m × Fin d)
  | .leaf _, _ => ∅
  | .read r i next, x => insert (r,i) ((next (x r i)).seen x)

def Proper (A : Tree m d Y) : Prop := ∀ x r, ∃ i, (r,i) ∉ A.seen x

theorem stable (A : Tree m d Y) (x y : Data m d)
    (h : ∀ r i, (r,i) ∈ A.seen x → y r i = x r i) :
    A.run y = A.run x ∧ A.seen y = A.seen x := by
  induction A with
  | leaf => exact ⟨rfl,rfl⟩
  | read r i next ih =>
    have he := h r i (by simp [seen])
    have hn := ih (x r i) (fun u j hj => h _ _ (mem_insert_of_mem hj))
    simp only [run, seen, he, hn.1, hn.2, and_self]

variable {A : Tree m d Y} (hA : A.Proper) (r : Fin m)

private def missed (hA : A.Proper) (r : Fin m) (x : Data m d) := (hA x r).choose

private def changeRow (hA : A.Proper) (r : Fin m) (x : Data m d) :=
  Function.update x r (flip (x r) (missed hA r x))

private theorem change_away {j : Fin m} (x : Data m d) (hj : j ≠ r) :
    changeRow hA r x j = x j := Function.update_of_ne hj _ _

private theorem change_at (x : Data m d) :
    changeRow hA r x r = flip (x r) (missed hA r x) := Function.update_self ..

private theorem change_stable (x : Data m d) :
    A.run (changeRow hA r x) = A.run x ∧ A.seen (changeRow hA r x) = A.seen x := by
  apply stable
  intro u j hj
  by_cases hu : u = r
  · subst u
    have hm : j ≠ missed hA r x := by
      intro he
      rw [he] at hj
      exact (hA x r).choose_spec hj
    rw [change_at, flip_away _ hm]
  rw [change_away hA r _ hu]

private theorem change_twice (x : Data m d) : changeRow hA r (changeRow hA r x) = x := by
  have he : missed hA r (changeRow hA r x) = missed hA r x := by
    have hc {s t : Finset (Fin m × Fin d)}
        (u : ∃ i, (r,i) ∉ s) (v : ∃ i, (r,i) ∉ t) (h : s = t) : u.choose = v.choose := by
      subst t
      rfl
    exact hc _ _ (change_stable hA r x).2
  funext j
  by_cases hj : j = r
  · subst j
    rw [change_at, change_at, he, flip_self]
  rw [change_away _ _ _ hj, change_away _ _ _ hj]

private theorem doubled (p : Fin m → Law (Word d)) (g : Y → ℝ) :
    2 * (Law.independent p).mean (fun x => g (A.run x)) =
      ∑ x : Data m d, table (p r) (missed hA r x) (x r) *
        (∏ j ∈ univ.erase r, p j (x j)) * g (A.run x) := by
  let e : Data m d ≃ Data m d :=
    ⟨changeRow hA r, changeRow hA r, change_twice hA r, change_twice hA r⟩
  rw [two_mul, Law.mean]
  conv_lhs => lhs; rw [← Equiv.sum_comp e]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  change (∏ j, p j (changeRow hA r x j)) * g (A.run (changeRow hA r x)) +
    (∏ j, p j (x j)) * g (A.run x) = _
  have he : (∏ j ∈ univ.erase r, p j (changeRow hA r x j)) =
      ∏ j ∈ univ.erase r, p j (x j) := by
    exact prod_congr rfl fun j hj => by rw [change_away hA r _ (mem_erase.mp hj).1]
  rw [(change_stable hA r x).1,
    ← mul_prod_erase _ _ (mem_univ r), ← mul_prod_erase _ (fun j => p j (x j)) (mem_univ r),
    change_at, he, table]
  ring

include hA in
private theorem one_row (p q : Fin m → Law (Word d))
    (he : table (p r) = table (q r)) (ho : ∀ j, j ≠ r → p j = q j) (g : Y → ℝ) :
    (Law.independent p).mean (fun x => g (A.run x)) =
    (Law.independent q).mean (fun x => g (A.run x)) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [doubled hA r, doubled hA r, he]
  exact sum_congr rfl fun x _ => by
    have hp : (∏ j ∈ univ.erase r, p j (x j)) = ∏ j ∈ univ.erase r, q j (x j) :=
      prod_congr rfl fun j hj => by rw [ho j (mem_erase.mp hj).1]
    rw [hp]

include hA in
/-- Fixing the observer's independent coins gives this equality for every choice
of the coins, every number of samples and every real-valued output statistic. -/
theorem indistinguishable {p q : Law (Word d)} (he : table p = table q) (g : Y → ℝ) :
    (p.iid m).mean (fun x => g (A.run x)) = (q.iid m).mean (fun x => g (A.run x)) := by
  let v := fun (S : Finset (Fin m)) (j : Fin m) => if j ∈ S then q else p
  have hs (S : Finset (Fin m)) :
      (p.iid m).mean (fun x => g (A.run x)) =
        (Law.independent (v S)).mean (fun x => g (A.run x)) := by
    induction S using Finset.induction_on with
    | empty => simp [v, Law.iid]
    | @insert i S hi ih =>
      refine ih.trans (one_row hA i _ _ ?_ ?_ g)
      · simp [v,hi,he]
      · intro j hj
        simp [v,hj]
  simpa [Law.iid, v] using hs univ

end Tree

/-- Any statistic omitting the erased coordinate has an unchanged law. -/
theorem marginal_of_table [Fintype Y] {p q : Law (Word d)} {i : Fin d}
    (h : table p i = table q i) (f : Word d → Y) (hf : ∀ x, f (flip x i) = f x) :
    p.map f = q.map f := by
  apply Law.ext_mean
  intro g
  have he (u : Law (Word d)) : 2 * (u.map f).mean g =
      ∑ x, table u i x * g (f x) := by
    rw [Law.mean_map, two_mul, Law.mean]
    conv_lhs => lhs; rw [← Equiv.sum_comp (flipEquiv i)]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    change u (flip x i) * g (f (flip x i)) + _ = _
    rw [hf, table]
    ring
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (by rw [he, he, h])

def pairTable (p : Law (Word d)) (i j : Fin d) := p.map fun x => (x i, x j)

private theorem miss_two {i j : Fin d} (hd : 3 ≤ d) :
    ∃ k : Fin d, k.val < 3 ∧ i ≠ k ∧ j ≠ k := by
  by_cases ha : i.val ≠ 0 ∧ j.val ≠ 0
  · exact ⟨⟨0,by omega⟩, by simp only [Ne,Fin.ext_iff]; omega⟩
  by_cases hb : i.val ≠ 1 ∧ j.val ≠ 1
  · exact ⟨⟨1,by omega⟩, by simp only [Ne,Fin.ext_iff]; omega⟩
  exact ⟨⟨2,by omega⟩, by simp only [Ne,Fin.ext_iff]; omega⟩

theorem pair_of_tables (hd : 3 ≤ d) {p q : Law (Word d)} (he : table p = table q) :
    pairTable p = pairTable q := by
  funext i j
  obtain ⟨k,_,hi,hj⟩ := miss_two (i := i) (j := j) hd
  exact marginal_of_table (congrFun he k) _ (fun x => by simp [flip_away x hi, flip_away x hj])

theorem pair_of_retained (hd : 4 ≤ d) {p q : Law (Word d)} (he : retained p = retained q) :
    pairTable p = pairTable q := by
  funext i j
  obtain ⟨k,hk,hi,hj⟩ := miss_two (i := i) (j := j) (by omega)
  exact marginal_of_table (i := k) (congrFun he ⟨k,by omega⟩) _
    (fun x => by simp [flip_away x hi, flip_away x hj])

/-- Even the complete collection of pairwise marginals can hide unit exceptional mass. -/
theorem hidden_from_pairs (hd : 4 ≤ d) :
    ∃ p q q' : Law (Word d), pairTable q = pairTable q' ∧ η p q = 0 ∧ η p q' = 1 := by
  match d with
  | 0 | 1 => omega
  | k+1+1 =>
    let A := Withheld.construction k
    refine ⟨A.p,A.q₀,A.q₁,pair_of_retained hd (Withheld.identical k),?_,?_⟩
    · simpa using A.attain Cost.exception 0
    · simpa [A] using A.attain Cost.exception 1

end FirstBatch.III

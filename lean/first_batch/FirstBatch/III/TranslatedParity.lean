import FirstBatch.III.Adaptive

/-!
# The access requirement for the parity observation in §6.2

The tree may adapt its next read and interleave samples. For any fixed
sample, an unread position can be flipped without changing either the
output or the set of visited addresses. On uniform inputs this gives an
exact factor of one half on branches omitting a position of that sample.
-/

noncomputable section
open Finset
namespace FirstBatch.III
variable {d k m : ℕ}

namespace Tree
variable {Y : Type} (A : Tree m d Y) (r : Fin m)

private def toggle (x : Data m d) (i : Fin d) : Data m d :=
  Function.update x r (flip (x r) i)

theorem missed_parity {x : Data m d} {i : Fin d} (h : (r,i) ∉ A.seen x) :
    ∃ y : Data m d, A.run y = A.run x ∧ A.seen y = A.seen x ∧
      parity (y r) = parity (x r) + 1 ∧
      ∀ p : Fin m × Fin d, p ≠ (r,i) → y p.1 p.2 = x p.1 p.2 := by
  have ho (p : Fin m × Fin d) (hp : p ≠ (r,i)) : toggle r x i p.1 p.2 = x p.1 p.2 := by
    rcases p with ⟨u,j⟩
    change toggle r x i u j = x u j
    by_cases hu : u = r
    · subst u
      rw [toggle,Function.update_self]
      exact flip_away _ (fun he => hp (by rw [he]))
    · rw [toggle,Function.update_of_ne hu]
  have hs := A.stable x (toggle r x i)
    (fun u j hu => ho (u,j) (fun e => h (e ▸ hu)))
  refine ⟨toggle r x i,hs.1,hs.2,?_,ho⟩
  rw [toggle,Function.update_self,parity_flip]

theorem parity_requires_all (g : Y → Bit) (hg : ∀ x, g (A.run x) = parity (x r))
    (x : Data m d) (i : Fin d) : (r,i) ∈ A.seen x := by
  by_contra hn
  obtain ⟨y,he,_,hp,_⟩ := A.missed_parity r hn
  exact bit_plus_one _ (hp.symm.trans ((hg y).symm.trans ((congrArg g he).trans (hg x))))

theorem all_parities_require_all (g : Y → Word m)
    (hg : ∀ x, g (A.run x) = sampleParity x) (x : Data m d) :
    A.seen x = univ := by
  ext ⟨u,i⟩
  simp only [mem_univ,iff_true]
  exact A.parity_requires_all u (fun y => g y u) (fun z => congrFun (hg z) u) x i

/-- The row and the branch are fixed before choosing which omitted bit to toggle. -/
def misses (x : Data m d) := ∃ i : Fin d, (r,i) ∉ A.seen x

private def partner (x : Data m d) : Data m d := by
  classical
  exact if h : A.misses r x then toggle r x h.choose else x

private theorem partner_spec (x : Data m d) :
    A.run (A.partner r x) = A.run x ∧ A.seen (A.partner r x) = A.seen x ∧
    (A.misses r x → parity (A.partner r x r) = parity (x r)+1) := by
  classical
  unfold partner
  split
  next h =>
    have hs := A.stable x (toggle r x h.choose) (by
      intro u j hj
      by_cases hu : u = r
      · subst u
        rw [toggle,Function.update_self]
        exact flip_away _ (fun e => h.choose_spec (e ▸ hj))
      rw [toggle,Function.update_of_ne hu])
    exact ⟨hs.1,hs.2,by simp [toggle]⟩
  next h => exact ⟨rfl,rfl,fun e => (h e).elim⟩

private theorem partner_twice (x : Data m d) : A.partner r (A.partner r x) = x := by
  classical
  by_cases h : A.misses r x
  · have he := (A.partner_spec r x).2.1
    have h' : A.misses r (A.partner r x) := by
      unfold misses at *
      rw [he]
      exact h
    have he' : h'.choose = h.choose := by
      have eq {s t : Finset (Fin m × Fin d)}
          (u : ∃ i, (r,i) ∉ s) (v : ∃ i, (r,i) ∉ t) (hs : s = t) :
          u.choose = v.choose := by
        subst t
        rfl
      exact eq h' h he
    rw [partner,dif_pos h',he']
    change toggle r (A.partner r x) h.choose = x
    rw [partner,dif_pos h]
    funext j
    by_cases hj : j = r
    · subst j
      simp [toggle]
    simp [toggle,hj]
  · simp [partner,h]

open scoped Classical

/-- Exact conditional success on the event of missing a bit, expressed as
an equality of masses, also covering a zero-probability event. -/
theorem half_on_missed (g : Y → Bit) :
    let U := Law.uniform (Data m d)
    2 * U.mean (fun x => if A.misses r x ∧ g (A.run x) = parity (x r) then 1 else 0) =
      U.mean (fun x => if A.misses r x then 1 else 0) := by
  classical
  intro U
  let e : Data m d ≃ Data m d :=
    ⟨A.partner r,A.partner r,A.partner_twice r,A.partner_twice r⟩
  let f (x : Data m d) : ℝ :=
    if A.misses r x ∧ g (A.run x) = parity (x r) then 1 else 0
  have eq : U.mean (fun x => f (A.partner r x)) = U.mean f := by
    rw [Law.mean_uniform,Law.mean_uniform,← Equiv.sum_comp e f]
    rfl
  change 2 * U.mean f = _
  rw [two_mul,← eq]
  conv_lhs => rhs; rw [eq]
  rw [← Law.mean_add]
  apply U.mean_congr
  intro x _
  have hs := A.partner_spec r x
  have hm : A.misses r (A.partner r x) ↔ A.misses r x := by simp only [misses,hs.2.1]
  by_cases h : A.misses r x
  · have hh := hs.2.2 h
    simp only [f,hs.1,hm,h,hh,true_and,if_true]
    rcases bit_cases (g (A.run x)) with hx | hx <;>
      rcases bit_cases (parity (x r)) with hy | hy <;> simp [hx,hy]
  · simp [f,hm,h]

theorem uniform_parity_guess (g : Y → Bit) (h : ∀ x, A.misses r x) :
    (Law.uniform (Data m d)).mean
      (fun x => if g (A.run x) = parity (x r) then 1 else 0) = 1/2 := by
  have hh := A.half_on_missed r g
  simp only [h,true_and,if_true,Law.mean_const] at hh
  linarith

end Tree
end FirstBatch.III

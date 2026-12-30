import FirstBatch.III.Partial
import FirstBatch.III.Glue

/-! # Literal column deletions

The repeated-label representation used by the transport proof is exactly
the pushforward deleting the corresponding coordinate. These statements
use only laws on the shorter words as the public reports. -/

noncomputable section
open Finset
namespace FirstBatch.III
variable {n : ℕ}

def erase (i : Fin (n+1)) (x : Word (n+1)) : Word n := fun j => x (i.succAbove j)

def deletions (p : Law (Word (n+1))) (i : Fin (n+1)) : Law (Word n) := p.map (erase i)

theorem erase_surjective (i : Fin (n+1)) : Function.Surjective (erase i) := by
  intro x
  refine ⟨Function.extend i.succAbove x 0, funext fun j => ?_⟩
  exact (Fin.succAbove_right_injective (p := i)).extend_apply _ _ _

theorem erase_eq (i : Fin (n+1)) (x y : Word (n+1)) :
    erase i y = erase i x ↔ y = x ∨ y = flip x i := by
  constructor
  · intro h
    have hh (k) (hk : k ≠ i) : x k = y k := by
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hk
      exact congrFun h.symm j
    by_cases hi : x i = y i
    · exact Or.inl (funext fun k => (if h : k = i then h.symm ▸ hi else hh k h).symm)
    · exact Or.inr (flip_unique hi hh)
  · rintro (rfl|rfl)
    · rfl
    · exact funext fun j => flip_away x (Fin.succAbove_ne i j)

theorem deleted_cell (p : Law (Word (n+1))) (i : Fin (n+1)) (x : Word (n+1)) :
    deletions p i (erase i x) = table p i x := by
  rw [deletions,Law.map_apply,table]
  have he (y : Word (n+1)) : (if erase i y = erase i x then p y else 0) =
      (if y = x then p y else 0) + (if y = flip x i then p y else 0) := by
    simp only [erase_eq]
    by_cases h : y = x
    · subst y
      simp [(flip_ne x i).symm]
    · simp [h]
  simp [he,sum_add_distrib]

theorem deletion_iff (p q : Law (Word (n+1))) (i : Fin (n+1)) :
    deletions p i = deletions q i ↔ table p i = table q i := by
  constructor
  · intro h
    funext x
    rw [← deleted_cell,← deleted_cell,h]
  · intro h
    ext z
    obtain ⟨x,rfl⟩ := erase_surjective i z
    rw [deleted_cell,deleted_cell,h]

theorem deletions_iff (p q : Law (Word (n+1))) :
    deletions p = deletions q ↔ table p = table q := by
  rw [funext_iff,funext_iff (f := table p)]
  exact forall_congr' (deletion_iff p q)

theorem deleted_uniform (t : Prob) (i : Fin (n+1)) :
    deletions ((parityLaw (n+1) 0).mix (parityLaw (n+1) 1) t) i = Law.uniform (Word n) := by
  ext z
  obtain ⟨x,rfl⟩ := erase_surjective i z
  rw [deleted_cell,uniform_reports (by omega),Law.uniform_apply,card_word,N_succ]

theorem gaps_congr {X Y : Type} {D : Law (Word (n+1)) → X} {E : Law (Word (n+1)) → Y}
    (h : ∀ p q, D p = D q ↔ E p = E q) (c : Cost) (t : Prob) :
    gaps D c t = gaps E c t := by simp only [gaps,h]

theorem theorem1_deleted (n : ℕ) (c : Cost) (t : Prob) :
    IsGreatest (gaps (@deletions n) c t) (t.val * Λ (n+1)) := by
  rw [gaps_congr deletions_iff]
  exact theorem1_max (by omega) c t

theorem corollary4_deleted (E : Encoding (n+1)) (c : Cost) (t : Prob) :
    IsGreatest (gaps (fun q => deletions (q.map E.toEquiv)) c t)
      (t.val * loss (dimension E)) := by
  rw [gaps_congr (E := reported E) (fun p q => deletions_iff _ _)]
  exact (corollary4 (by omega) E c t).1

def prefixDeletions (p : Law (Word (n+1))) (i : {i : Fin (n+1) // i.val+1 < n+1}) :=
  deletions p i.val

theorem proposition5_deleted (hn : 1 ≤ n) (c : Cost) (t : Prob) :
    IsGreatest (gaps (@prefixDeletions n) c t) t.val := by
  have h (p q : Law (Word (n+1))) : prefixDeletions p = prefixDeletions q ↔ retained p = retained q :=
    funext_iff.trans ((forall_congr'
      (fun i : {i : Fin (n+1) // i.val+1 < n+1} => deletion_iff p q i.val)).trans funext_iff.symm)
  rw [gaps_congr h]
  exact proposition5 (by omega) c t

/-- The single-table transfer of section 5.2. Only surplus mass is sent
to the other member of a cell, so the moved mass is exactly TV. -/
theorem move_excess {d : ℕ} {p q : Law (Word d)} {i : Fin d} (h : table p i = table q i) :
    ∃ w, Coupling p q w ∧ (∀ x y, 0 < w (x,y) → y = x ∨ y = flip x i) ∧
      w.mean (fun z => if z.1 ≠ z.2 then 1 else 0) = tv p q := by
  let stay := fun x => min (p x) (q x)
  let move := fun x => p x - stay x
  let a := fun z : Word d × Word d =>
    (if z.1 = z.2 then stay z.1 else 0) + (if flip z.1 i = z.2 then move z.1 else 0)
  have hn (z) : 0 ≤ a z := by
    have h₀ : 0 ≤ stay z.1 := le_min (p.nonneg _) (q.nonneg _)
    have h₁ : 0 ≤ move z.1 := sub_nonneg.mpr (min_le_left ..)
    unfold a
    split_ifs <;> linarith
  have hs (x) : ∑ y, a (x,y) = p x := by
    simp [a,sum_add_distrib,move]
  have ht : ∑ z, a z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hs,p.total]
  let w := Law.ofFun a hn ht
  have hc : Coupling p q w := by
    refine ⟨Law.ext fun x => (w.first_mass x).trans (hs x),?_⟩
    ext y
    rw [Law.second_mass]
    change (∑ x, a (x,y)) = q y
    have he (x) : flip x i = y ↔ x = flip y i := (flipEquiv i).apply_eq_iff_eq_symm_apply
    have eq : p y + p (flip y i) = q y + q (flip y i) := congrFun h y
    simp only [a,he,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,move,stay]
    rcases le_total (p y) (q y) with h | h
    · rw [min_eq_left h,min_eq_right (by linarith)]
      linarith
    · rw [min_eq_right h,min_eq_left (by linarith)]
      linarith
  refine ⟨w,hc,?_,?_⟩
  · intro x y hy
    change 0 < a (x,y) at hy
    by_contra! hn
    simp [a,hn.1.symm,hn.2.symm] at hy
  · have he (x) : (∑ y, a (x,y) * (if x ≠ y then 1 else 0)) = move x := by
      have hj (y) : a (x,y) * (if x ≠ y then 1 else 0) =
          if flip x i = y then move x else 0 := by
        by_cases h : x = y
        · subst y
          simp
        · simp [a,h]
      simp only [hj,sum_ite_eq,mem_univ,↓reduceIte]
    have hv (x) : |q x - p x| = 2*move x + q x - p x := by
      unfold move stay
      rcases le_total (p x) (q x) with hp | hp
      · rw [min_eq_left hp,abs_of_nonneg (sub_nonneg.mpr hp)]
        ring
      · rw [min_eq_right hp,abs_of_nonpos (sub_nonpos.mpr hp)]
        ring
    rw [Law.mean,Fintype.sum_prod_type,tv]
    change (∑ x, ∑ y, a (x,y) * (if x ≠ y then 1 else 0)) = _
    simp only [he,hv,sum_sub_distrib,sum_add_distrib,← mul_sum,p.total,q.total]
    ring

end FirstBatch.III

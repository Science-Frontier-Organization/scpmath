import FirstBatch.III.Finite
import Mathlib.Data.Fin.Tuple.Basic

/-! # Gluing prescribed marginals along a finite chain

Conditioning at a cell of mass zero contributes zero. All formulas use
finite probability tables, with no disintegration assumption. -/

noncomputable section
open Finset
namespace FirstBatch.III

namespace Law

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem first_mass (p : Law (X × Y)) (x : X) :
    p.map Prod.fst x = ∑ y, p (x,y) := by
  classical
  rw [map_apply,Fintype.sum_prod_type]
  rw [sum_comm]
  simp

theorem second_mass (p : Law (X × Y)) (y : Y) :
    p.map Prod.snd y = ∑ x, p (x,y) := by
  classical
  rw [map_apply,Fintype.sum_prod_type]
  simp

/-- Join a new left neighbor onto an arbitrary history by its first value `f`. -/
theorem glue (p : Law (X × Y)) (q : Law Z) (f : Z → Y)
    (h : p.map Prod.snd = q.map f) :
    ∃ w : Law (X × Z), w.map Prod.snd = q ∧ w.map (fun z => (z.1,f z.2)) = p := by
  classical
  let u := q.map f
  let a := fun x z => p (x,f z) * q z / u (f z)
  have hcol (z) : ∑ x, a x z = q z := by
    unfold a
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← second_mass, h, ← div_eq_mul_inv]
    rcases (q.nonneg z).eq_or_lt with hz | hz
    · rw [← hz,mul_zero,zero_div]
    · exact mul_div_cancel_left₀ _ (q.map_pos f z hz).ne'
  have hs : (∑ z : X × Z, a z.1 z.2) = 1 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [hcol,total]
  have hn (x z) : 0 ≤ a x z := div_nonneg (mul_nonneg (p.nonneg _) (q.nonneg _)) (u.nonneg _)
  let w := ofFun (fun z : X × Z => a z.1 z.2) (fun z => hn _ _) hs
  refine ⟨w, Law.ext fun z => (second_mass w z).trans (hcol z), ?_⟩
  apply ext_mean
  intro g
  rw [mean_map, mean, mean, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  let k := fun y => p (x,y) * g (x,y) / u y
  calc
    _ = q.mean (fun z => k (f z)) := by
      refine sum_congr rfl fun z _ => ?_
      change a x z * g (x,f z) = q z * k (f z)
      unfold a k
      ring
    _ = u.mean k := (q.mean_map f k).symm
    _ = _ := by
      refine sum_congr rfl fun y _ => ?_
      rcases (p.nonneg (x,y)).eq_or_lt with hy | hy
      · simp [k, ← hy]
      · have hu : 0 < u y := by rw [show u = _ from h.symm]; exact p.map_pos Prod.snd _ hy
        exact mul_div_cancel₀ _ hu.ne'

end Law

/-- Simultaneously realize every one-stage law and adjacent two-stage law. -/
theorem glue_chain {X : Type} [Fintype X] (n : ℕ) (p : Fin (n+1) → Law X)
    (e : Fin n → Law (X × X))
    (he : ∀ j, (e j).map Prod.fst = p j.castSucc ∧ (e j).map Prod.snd = p j.succ) :
    ∃ w : Law (Fin (n+1) → X),
      (∀ i, w.map (fun x => x i) = p i) ∧
      ∀ j : Fin n, w.map (fun x => (x j.castSucc,x j.succ)) = e j := by
  induction n with
  | zero =>
    refine ⟨(p 0).map (fun x _ => x),?_,fun j => Fin.elim0 j⟩
    intro i
    rw [show i = 0 by apply Fin.ext; simp,Law.map_map]
    exact Law.map_id _
  | succ n ih =>
    obtain ⟨q,hq,hq'⟩ := ih (fun i => p i.succ) (fun j => e j.succ)
      (fun j => by simpa only [Fin.succ_castSucc] using he j.succ)
    have h : (e 0).map Prod.snd = q.map (fun x => x 0) := (he _).2.trans (hq 0).symm
    obtain ⟨w,hw,hp⟩ := Law.glue (e 0) q (fun x => x 0) h
    refine ⟨w.map (fun z => Fin.cons z.1 z.2), ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        have hx := (congrArg (fun v => Law.map v Prod.fst) hp).trans (he 0).1
        simpa only [Law.map_map, Fin.cons_zero, Fin.castSucc_zero] using hx
      | succ i =>
        have hx := (congrArg (fun v => Law.map v (fun x => x i)) hw).trans (hq i)
        simpa only [Law.map_map, Fin.cons_succ] using hx
    · intro j
      cases j using Fin.cases with
      | zero => simpa only [Law.map_map, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using hp
      | succ j =>
        have hx := (congrArg (fun v => Law.map v (fun x => (x j.castSucc,x j.succ))) hw).trans (hq' j)
        simpa only [Law.map_map, ← Fin.succ_castSucc, Fin.cons_succ] using hx

end FirstBatch.III

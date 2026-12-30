import ProbeNormal
import Mathlib.Logic.Function.Basic

/-! # VI Remark 3.3. Erasing cycles without inserting or reordering queries -/

namespace FirstBatch.VI.Halt
open Phase7B Phase7B.Uniform Phase7B.Probe
open Phase6B.Semantic Classical

variable {n : ℕ} {x : Tape n} {t w : List (Fin n)}

variable {Q I : Type} {F : Q → Prop} {E : Q → Q → List I → Prop}
  {q r : Q} {vs : List Q} {u z : List I}

/-- A finite path without repeated configurations, including the last
configuration. A step can carry a whole block of consecutive probes. -/
inductive Simple (F : Q → Prop) (E : Q → Q → List I → Prop) :
    Q → List Q → List I → Prop
  | done {q} : F q → Simple F E q [q] []
  | step {q r vs u z} : E q r u → q ∉ vs → Simple F E r vs z →
      Simple F E q (q::vs) (u++z)

lemma Simple.nodup (p : Simple F E q vs u) : vs.Nodup := by
  induction p with
  | done => simp
  | step _ h _ ih => exact List.nodup_cons.mpr ⟨h,ih⟩

lemma Simple.suffix (p : Simple F E q vs u) (hr : r ∈ vs) :
    ∃ l y, Simple F E r l y ∧ y.Sublist u := by
  induction p with
  | done h =>
    rw [List.mem_singleton] at hr
    exact ⟨_,_,.done (hr ▸ h),.refl _⟩
  | step e h p ih =>
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨_,_,.step e h p,.refl _⟩
    obtain ⟨l,y,hy,he⟩ := ih hr
    exact ⟨l,y,hy,he.trans (List.sublist_append_right ..)⟩

def Reduced (F : Q → Prop) (E : Q → Q → List I → Prop) (q : Q) (u : List I) : Prop :=
  ∃ vs z, Simple F E q vs z ∧ z.Sublist u

lemma Reduced.stop (h : F q) : Reduced F E q [] := ⟨_,_,.done h,.refl _⟩

lemma Reduced.prepend (e : E q r u) (h : Reduced F E r z) : Reduced F E q (u++z) := by
  obtain ⟨vs,y,hy,he⟩ := h
  by_cases hq : q ∈ vs
  · obtain ⟨l,w,p,hw⟩ := hy.suffix hq
    exact ⟨l,w,p,(hw.trans he).trans (List.sublist_append_right ..)⟩
  exact ⟨_,_,.step e hq hy,he.append_left _⟩

theorem cost_sublist (h : z.Sublist u) : cost z ≤ cost u := by
  have hhit (i : I) : hits i z ≤ hits i u := h.countP_le
  exact list_bound (repeated_nd z) (fun i hi =>
    (twice ..).mpr (Nat.le_trans ((twice ..).mp hi) (hhit i)))

def edge (M : System n Q) (x : Tape n) (q r : Q) (t : List (Fin n)) : Prop :=
  (M.internal q r ∧ t = []) ∨ ∃ i, M.query q i (x i) r ∧ t = [i]

variable {M : System n Q}

lemma replay (p : Simple M.final (edge M x) q vs t) : M.Run x q t := by
  induction p with
  | done h => exact .done h
  | step e _ _ ih =>
    rcases e with ⟨e,rfl⟩|⟨i,e,rfl⟩
    · exact .silent e ih
    · exact .probe e ih

theorem run_simple (h : M.Run x q t) : Reduced M.final (edge M x) q t := by
  induction h with
  | done h => exact .stop h
  | silent h _ ih => exact Reduced.prepend (u:=[]) (.inl ⟨h,rfl⟩) ih
  | @probe _ _ _ i h _ ih => exact Reduced.prepend (u:=[i]) (.inr ⟨i,h,rfl⟩) ih

theorem erase_cycles (h : M.Run x q t) (pool : List Q) (full : ∀ a, a ∈ pool) :
    ∃ vs z, Simple M.final (edge M x) q vs z ∧ vs.Nodup ∧ vs.length ≤ pool.length ∧
      M.Run x q z ∧ z.Sublist t ∧ cost z ≤ cost t := by
  obtain ⟨vs,z,p,hz⟩ := run_simple h
  exact ⟨vs,z,p,p.nodup,list_bound p.nodup (fun i _ => full i),replay p,hz,cost_sublist hz⟩

end FirstBatch.VI.Halt

import FirstBatch.VI.HaltSimple

/-! # The polynomial cap on shortened computations in numerical controls -/
namespace FirstBatch.VI.Halt
open Phase7B Phase7B.Uniform Phase7B.Probe
open Phase6B.Semantic Classical

variable {n : ℕ} {x : Tape n} {t w : List (Fin n)}

variable {R : Rules} {q i : ℕ} {vs : List ℕ}

def arc (R : Rules) (x : Tape n) (q r : ℕ) (t : List (Fin n)) : Prop :=
  ∃ v, q < R.cap n ∧ live q ∧ v < R.choices n ∧ R.jump x q v = r ∧ R.reads n q v = t

lemma reduced_macro (h : Goes R x i q t) :
    Reduced (· = 1) (arc R x) q t := by
  induction h with
  | done => exact .stop rfl
  | @go i q v t hq ha hv _ ih =>
    exact Reduced.prepend (u:=R.reads n q v) ⟨v,hq,ha,hv,rfl,rfl⟩ ih

lemma macro_simple (h : Simple (· = 1) (arc R x) q vs t) (h1 : 1 < R.cap n) :
    (∀ a ∈ vs, a ∈ List.range (R.cap n)) ∧
    ∃ i, vs.length = i+1 ∧ Goes R x i q t := by
  induction h with
  | done h =>
    change _ = 1 at h
    subst_vars
    exact ⟨by simpa using h1,0,rfl,.done⟩
  | @step q r vs u z e _ _ ih =>
    obtain ⟨v,hq,ha,hv,rfl,rfl⟩ := e
    obtain ⟨hs,i,hl,p⟩ := ih
    refine ⟨?_,i+1,by rw [List.length_cons,hl],.go hq ha hv p⟩
    intro a h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_range.mpr hq
    exact hs _ h

theorem shorten (h : Goes R x i q t) (h1 : 1 < R.cap n) :
    ∃ j u, j < R.cap n ∧ Goes R x j q u ∧ u.Sublist t ∧ cost u ≤ cost t := by
  obtain ⟨vs,u,p,hu⟩ := reduced_macro h
  obtain ⟨hs,j,hj,g⟩ := macro_simple p h1
  have bound := list_bound p.nodup hs
  rw [List.length_range,hj] at bound
  exact ⟨j,u,bound,g,hu,cost_sublist hu⟩

end FirstBatch.VI.Halt

import FirstBatch.VI.HaltPrefix

/-!
# Completing a possibly interrupted instruction

Even if a finite trace ends inside a guard, the remainder of that
instruction completes it to a sequence of whole rounds.
-/
namespace FirstBatch.VI.Halt
open Phase7B Phase7B.Uniform Phase7B.Probe
open Phase6B.Semantic Classical

variable {n : ℕ} {x : Tape n} {t w : List (Fin n)}

variable {P : Program}

def Across (P : Program) (x : Tape n) (s : P.State n) (t : List (Fin n)) : Prop :=
  match s with
  | .inl q => ∃ u, Prefix (ordinary P) x q.val (t++u)
  | .inr (q,v,j,a) =>
    ∃ u r, t++u = trace (P.rest q v j)++r ∧
      Prefix (ordinary P) x (P.next n q v (P.C.out (execute x a (P.rest q v j)))).val r

lemma observed_entry {q : P.Q n} {v : P.V n} (ha : P.active n q)
    (p : Across P x (.inr (q,v,P.pc0 n,P.C.init)) t) : Across P x (.inl q) t := by
  obtain ⟨u,r,h,e⟩ := p
  simp only [Program.rest,Program.pc0,List.drop_zero] at h e
  have eq : P.C.out (execute x P.C.init (P.code n q v)) = P.guard.eval x (P.env n q v) :=
    compile_ok _ _ _
  rw [eq] at e
  rw [P.trace_code] at h
  exact ⟨u,h.symm ▸ Prefix.go (R:=ordinary P) q.isLt ha v.isLt ((clipped q v).mp e)⟩

theorem observe {s : P.State n} (p : (free P n).Run x s t) : Across P x s t := by
  induction p with
  | @done a _ =>
    rcases a with q | ⟨q,v,j,a⟩
    · exact ⟨[],.stop _⟩
    · exact ⟨trace (P.rest q v j),[],by rw [List.append_nil];rfl,.stop _⟩
  | @silent a b t h _ ih =>
    change P.silent n a b at h
    rcases a with q | ⟨q,v,j,a⟩
    · obtain ⟨ha,v,rfl⟩ := h
      exact observed_entry ha ih
    · simp only [Program.silent] at h
      cases he : (P.code n q v)[j.val]? with
      | none =>
        rw [he] at h
        simp only at h
        subst b
        obtain ⟨u,p⟩ := ih
        exact ⟨u,t++u,by rw [P.at_end _ _ _ he]; rfl,by rw [P.at_end _ _ _ he]; exact p⟩
      | some w =>
        rw [he] at h
        cases w with
        | query => exact False.elim h
        | localOp f =>
          simp only at h
          subst b
          obtain ⟨u,r,y,z⟩ := ih
          exact ⟨u,r,by rw [P.at_tick _ _ _ _ he]; exact y,by rw [P.at_tick _ _ _ _ he]; exact z⟩
  | @probe a b t i h _ ih =>
    change P.probe n a i (x i) b at h
    rcases a with q | ⟨q,v,j,a⟩
    · exact False.elim h
    · simp only [Program.probe] at h
      cases he : (P.code n q v)[j.val]? with
      | none =>
        rw [he] at h
        exact False.elim h
      | some w =>
        rw [he] at h
        cases w with
        | localOp => exact False.elim h
        | query k f =>
          have hi : i=k ∧ b=.inr (q,v,P.inc n j,f (x i) a) := h
          obtain ⟨rfl,rfl⟩ := hi
          obtain ⟨u,r,y,z⟩ := ih
          exact ⟨u,r,by rw [P.at_tick _ _ _ _ he]; exact congrArg (List.cons i) y,
            by rw [P.at_tick _ _ _ _ he]; exact z⟩

end FirstBatch.VI.Halt

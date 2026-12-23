import Separation
import Tabulate

namespace Phase7B.Uniform
open Table

namespace Program
variable (P : Program) {n : Nat} (x : Tape n)

theorem grows (i : Nat) (q : P.Q n) : P.bit x i q=true → P.bit x (i+1) q=true := by
  induction i generalizing q with
  | zero => simp [P.zero x]
  | succ i ih =>
    rw [P.successor,P.successor]
    rintro (rfl|⟨a,v,h⟩)
    · exact .inl rfl
    · exact .inr ⟨a,v,ih _ h⟩

theorem advances (i : Nat) (eq : P.bit x i=P.bit x (i+1)) :
    P.bit x (i+1)=P.bit x (i+2) := by
  funext q
  apply Bool.eq_iff_iff.mpr
  rw [P.successor,P.successor]
  simp only [eq]

theorem stationary : P.bit x (P.cap n)=P.bit x (P.cap n+1) := by
  have h := stable (List.finRange (P.cap n)) fins_full _ (P.grows x) (P.advances x)
  simpa only [List.length_finRange] using h

theorem sound_bit (i : Nat) (q : P.Q n) (h : P.bit x i q=true) : ∃ t, P.Macro x q t := by
  induction i generalizing q with
  | zero => simp [P.zero x] at h
  | succ i ih =>
    rcases (P.successor ..).mp h with rfl | ⟨a,v,hv⟩
    · exact ⟨_,.done⟩
    · obtain ⟨t,h'⟩ := ih _ hv
      exact ⟨_,.go a h'⟩

theorem complete_bit {q t} (h : P.Macro x q t) : P.bit x (P.cap n) q=true := by
  induction h with
  | done =>
    rw [P.stationary,P.successor]
    exact .inl rfl
  | @go q v r a _ ih =>
    rw [P.stationary,P.successor]
    exact .inr ⟨a,v,ih⟩

theorem table_correct : P.table.language=P.language := by
  funext k y
  apply propext
  change P.bit y (P.cap k) (P.start k)=true ↔
    ∃ t, (P.system k).Run y (.inl (P.start k)) t
  simp only [P.exact_trace]
  exact ⟨P.sound_bit y _ _,fun ⟨_,h⟩ => P.complete_bit y h⟩
end Program

theorem to_P : Sub NL Table.P := by
  rintro f ⟨A,rfl⟩
  exact ⟨_,A.table_correct⟩

theorem strict_P : Proper RO Table.P ∧ Proper (RR den) Table.P :=
  ⟨outer Table.P to_P _ ⟨0,fun _ _ => Nat.zero_le _⟩,
   outer Table.P to_P quota ⟨0,fun _ _ => Nat.le_refl _⟩⟩

#print axioms Program.table_correct
#print axioms to_P
#print axioms strict_P
end Phase7B.Uniform

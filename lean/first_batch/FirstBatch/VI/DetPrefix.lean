import FirstBatch.VI.DetStoreProof

/-! # VI §6.5 — an increasing read-once program with the exact prefix trace. -/

namespace FirstBatch.VI.Store
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.Order

variable {n m d : Nat} {A : Loop} {P : Program} {t : Term}
  {C : Nat → Nat} {x : Tape n} {w : List (Fin n)}

abbrev loading (A : Loop) (d : Nat) (x : Tape n) (m j : Nat) :=
  load A d n m (packed x j) j (2^j)

theorem load_iff (le : m ≤ n) (sz : 2^m ≤ (n+2)^d) (room : peak A d P n ≤ C n)
    (g : P.guard = .read t) (det : P.guesses = 0)
    (x : Tape n) {j : Nat} (hj : j ≤ m) (w : List (Fin n)) :
    Has (rules A d P t C) x (loading A d x m j) w ↔
      P.language m (window m x) ∧ w = (addresses le).drop j := by
  have hq : loading A d x m j < C n :=
    slot_bound le sz room (Nat.lt_of_lt_of_le (packed_lt x j)
      (Nat.pow_le_pow_right (by decide) hj)) (Nat.zero_le _) hj
  have l : live (loading A d x m j) := slot_live ..
  have h : 0 < (rules A d P t C).choices n := by exact Nat.succ_pos 0
  rcases Nat.eq_or_lt_of_le hj with rfl|a
  · rw [Sim.silent (R:=rules A d P t C) (s:=saved A d x _ 0) hq l h,
      run_iff le sz room g det]
    · rw [List.drop_eq_nil_of_le (by simp [addresses])]
    · intro v
      simp only [rules,flat,loading,load_eval le sz (Nat.le_refl _),loadStep,
        if_neg (Nat.lt_irrefl _),Probe.skip,no_ask]
    · intro v
      simp only [rules,flat,loading,load_eval le sz (Nat.le_refl _),loadStep,
        if_neg (Nat.lt_irrefl _),Probe.skip,Action.to,saved]
  · have jn := Nat.lt_of_lt_of_le a le
    have r (v) : (rules A d P t C).reads n (loading A d x m j) v = [⟨j,jn⟩] := by
      simp only [rules,flat,loading,load_eval le sz hj,loadStep,if_pos a,ask,dif_pos jn]
    have jump (v) : (rules A d P t C).jump x (loading A d x m j) v =
        loading A d x m (j+1) := by
      simp only [rules,flat,loading,load_eval le sz hj,loadStep,if_pos a,
        Action.to,packed,Nat.pow_succ]
    rw [DetTable.one_step hq l h r jump,addresses_step le a]
    constructor
    · rintro ⟨u,rfl,h⟩
      obtain ⟨p,rfl⟩ := (load_iff le sz room g det x (j:=j+1) a u).mp h
      exact ⟨p,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨_,rfl,(load_iff le sz room g det x (j:=j+1) a _).mpr ⟨p,rfl⟩⟩
termination_by m-j

variable {K : Nat → Nat} {f : Language}

/-- The only size hypothesis needed by the actual compiler is an
integer polynomial bound for 2^K. -/
theorem compile (log : LogMap K) (le : ∀ n, K n ≤ n)
    (small : Poly (fun n => 2^(K n))) (hf : L f) :
    ∃ B : Program, Single B ∧ B.guesses = 0 ∧
      ∀ {n} (x : Tape n) w, Success B x w ↔ changed K f n x ∧ w = addresses (le n) := by
  obtain ⟨A,r⟩ := log
  obtain ⟨d,sz⟩ := small
  obtain ⟨Q,det,rfl⟩ := hf
  obtain ⟨P,⟨t,g⟩,h,e⟩ := single_probe Q
  obtain ⟨s,room⟩ := space A d P
  obtain ⟨B,one,_,guess,b⟩ := write_program (compiled A d P t) s 0
  refine ⟨B,one,guess,?_⟩
  intro n x w
  let C := fun n : Nat => (n+2)^(s+2)
  have u : P.language (K n) (window (K n) x) ↔ changed K Q.language n x := by
    unfold changed
    rw [Success.language,Success.language]
    exact exists_congr (e _)
  have v := load_iff (C:=C) (le n) (sz n) (room n) g (h.trans det) x (Nat.zero_le _) w
  rw [u,List.drop_zero] at v
  rw [counted,b,show (fun n : Nat => (n+2)^0) = (fun _ => 1) by simp]
  change Has (rules A d P t C) x (Sim.pre 0) w ↔ _
  rw [startup (r n) (room n)]
  exact v

theorem belongs (log : LogMap K) (le : ∀ n, K n ≤ n)
    (small : Poly (fun n => 2^(K n))) (hf : L f) :
    D (fun _ => 0) (changed K f) ∧ OnePass (changed K f) := by
  obtain ⟨B,_,det,e⟩ := compile log le small hf
  have eq : B.language = changed K f := by
    funext n x
    apply propext
    rw [Success.language]
    exact ⟨fun ⟨w,h⟩ => ((e x w).mp h).1,fun h => ⟨_,(e x _).mpr ⟨h,rfl⟩⟩⟩
  refine ⟨⟨B,det,?_,eq⟩,B,eq,?_⟩
  · rintro n x ⟨w,h⟩
    exact ⟨w,h,by rw [((e x w).mp h).2,cost_zero]⟩
  · rintro n x ⟨w,h⟩
    exact ⟨w,h,by rw [((e x w).mp h).2]; exact increasing _⟩

#print axioms compile
#print axioms belongs
end FirstBatch.VI.Store

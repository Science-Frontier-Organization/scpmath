import FirstBatch.III.LocalTables
import FirstBatch.III.Glue
import FirstBatch.III.Path

/-! # Exact global feasibility of the adjacent profiles (section 3.2)

A state is the pair of potential outputs at one stage. The three readouts
are the control, treatment, and disagreement bits. A joint law on state
trajectories is equivalent to a coupling of full path laws. -/

noncomputable section
open Finset
namespace FirstBatch.III.Adjacent
open Local

variable {n : ℕ}

abbrev States (n : ℕ) := Fin (n+1) → Pair
abbrev Profile (n : ℕ) := Fin (n+1) → ℝ
abbrev Changes (n : ℕ) := Fin n → ℝ

def paths (n : ℕ) : States n ≃ Word (n+1) × Word (n+1) where
  toFun s := (fun i => (s i).1,fun i => (s i).2)
  invFun z := fun i => (z.1 i,z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def stage (w : Law (States n)) (i : Fin (n+1)) := means (w.map (fun s => s i))
def edge (w : Law (States n)) (j : Fin n) :=
  means (w.map (fun s => s j.castSucc + s j.succ))

def joint (w : Law (States n)) (j : Fin n) :=
  w.map (fun s => (s j.castSucc,s j.succ))

theorem local_feasible (w : Law (States n)) (j : Fin n) :
    edgeFeasible (stage w j.castSucc) (stage w j.succ) (edge w j) := by
  apply (local_edge ..).mp
  exact ⟨joint w j, by rw [joint, Law.map_map]; rfl, by rw [joint, Law.map_map]; rfl,
    by rw [joint, Law.map_map]; rfl⟩

theorem profiles_iff (f : Fin (n+1) → Axis → ℝ) (a : Fin n → Axis → ℝ) :
    (∃ w : Law (States n), stage w = f ∧ edge w = a) ↔
      (∀ i, valid (f i)) ∧
      ∀ j, valid (a j) ∧ ∀ k, a j k ∈ interval (f j.castSucc k) (f j.succ k) := by
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact ⟨fun _ => valid_means _,fun j => (local_feasible w j).2.2⟩
  · rintro ⟨hf,ha⟩
    let p := fun i => pairLaw (f i) (hf i)
    have h := fun j => (local_edge (f j.castSucc) (f j.succ) (a j)).mpr
      ⟨hf _,hf _,ha j⟩
    choose e he using h
    have hp (j) : (e j).map Prod.fst = p j.castSucc ∧ (e j).map Prod.snd = p j.succ := by
      exact ⟨means_injective ((he j).1.trans (means_pairLaw ..).symm),
        means_injective ((he j).2.1.trans (means_pairLaw ..).symm)⟩
    obtain ⟨w,hw,hw'⟩ := glue_chain n p e hp
    refine ⟨w,funext (fun i => ?_),funext (fun j => ?_)⟩
    · rw [stage,hw]
      exact means_pairLaw ..
    · have hx := (he j).2.2
      rw [← hw',Law.map_map] at hx
      exact hx

/-- The observed one-stage means and the adjacent disagreements in each arm. -/
structure Tables (n : ℕ) where
  p₀ : Profile n
  p₁ : Profile n
  a₀ : Changes n
  a₁ : Changes n

def report (w : Law (States n)) : Tables n :=
  ⟨fun i => stage w i 0,fun i => stage w i 1,fun j => edge w j 0,fun j => edge w j 1⟩

def phi (w : Law (States n)) : Profile n := fun i => stage w i 2
def omega (w : Law (States n)) : Changes n := fun j => edge w j 2

/-- This is the actual two-stage law in an arm (k = 0,1), or of the
disagreement process (k = 2). -/
def consecutive (w : Law (States n)) (k : Axis) (j : Fin n) : Law Pair :=
  w.map (fun s => (read k (s j.castSucc),read k (s j.succ)))

theorem consecutive_means (w : Law (States n)) (k : Axis) (j : Fin n) :
    means (consecutive w k j) = three (stage w j.castSucc k) (stage w j.succ k) (edge w j k) := by
  funext i
  rcases axis_cases i with rfl | rfl | rfl <;>
    simp only [consecutive,three_zero,three_one,three_two,stage,edge,means,Law.mean_map,
      read_zero,read_one,read_two,read_add]

theorem consecutive_identified {u v : Law (States n)} (h : report u = report v) (j : Fin n) :
    consecutive u 0 j = consecutive v 0 j ∧ consecutive u 1 j = consecutive v 1 j := by
  constructor
  · apply means_injective
    rw [consecutive_means, consecutive_means]
    exact congrArg (fun t => three (Tables.p₀ t j.castSucc) (t.p₀ j.succ) (t.a₀ j)) h
  · apply means_injective
    rw [consecutive_means, consecutive_means]
    exact congrArg (fun t => three (Tables.p₁ t j.castSucc) (t.p₁ j.succ) (t.a₁ j)) h

/-- Consistency with the same one-stage law at every overlap. -/
def Consistent (H : Tables n) : Prop :=
  (∀ i, H.p₀ i ∈ Set.Icc (0 : ℝ) 1 ∧ H.p₁ i ∈ Set.Icc (0 : ℝ) 1) ∧
  ∀ j, H.a₀ j ∈ interval (H.p₀ j.castSucc) (H.p₀ j.succ) ∧
       H.a₁ j ∈ interval (H.p₁ j.castSucc) (H.p₁ j.succ)

def admissible (H : Tables n) (φ : Profile n) (ω : Changes n) : Prop :=
  (∀ i, φ i ∈ interval (H.p₀ i) (H.p₁ i)) ∧
  ∀ j, ω j ∈ interval (H.a₀ j) (H.a₁ j) ∩ interval (φ j.castSucc) (φ j.succ)

theorem report_consistent (w : Law (States n)) : Consistent (report w) := by
  constructor
  · intro i
    have h := (interval_iff ..).mp (show valid (stage w i) from valid_means _)
    change stage w i 0 ∈ Set.Icc (0 : ℝ) 1 ∧ stage w i 1 ∈ Set.Icc (0 : ℝ) 1
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · intro j
    exact ⟨(local_feasible w j).2.2.2 0, (local_feasible w j).2.2.2 1⟩

theorem report_admissible (w : Law (States n)) : admissible (report w) (phi w) (omega w) :=
  ⟨fun _ => valid_means _, fun j => ⟨valid_means _, (local_feasible w j).2.2.2 2⟩⟩

/-- Full attainability including the case of permitted separations. -/
theorem attainable_iff {H : Tables n} (hc : Consistent H) (φ : Profile n) (ω : Changes n) :
    (∃ w, report w = H ∧ phi w = φ ∧ omega w = ω) ↔ admissible H φ ω := by
  constructor
  · rintro ⟨w,rfl,rfl,rfl⟩
    exact report_admissible w
  · rintro ⟨hf,ha⟩
    let f := fun i => three (H.p₀ i) (H.p₁ i) (φ i)
    let a := fun j => three (H.a₀ j) (H.a₁ j) (ω j)
    have he (j) (k : Axis) : a j k ∈ interval (f j.castSucc k) (f j.succ k) := by
      rcases axis_cases k with rfl | rfl | rfl
      · exact (hc.2 j).1
      · exact (hc.2 j).2
      · exact (ha j).2
    obtain ⟨w,hw,hw'⟩ := (profiles_iff f a).mpr ⟨hf,fun j => ⟨(ha j).1,he j⟩⟩
    refine ⟨w,?_,?_,?_⟩
    · unfold report
      rw [hw,hw']
      rfl
    · unfold phi
      rw [hw]
      rfl
    · unfold omega
      rw [hw']
      rfl

end FirstBatch.III.Adjacent

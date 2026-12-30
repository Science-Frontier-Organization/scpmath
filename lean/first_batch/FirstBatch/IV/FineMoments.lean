import FirstBatch.IV.Neighborhood

/-! # Collision and diagonal moments at the rounded clock -/

open Finset
open scoped Classical

namespace FirstBatch.IV.ClockGrid
noncomputable section
open Slot Grid

variable {b n i k : ℕ} {R : ℝ}

def localBound (b : ℕ) (R : ℝ) := 2*(width b 0+1)*radius b R

lemma localBound_nonneg (b : ℕ) (hR : 0 ≤ R) : 0 ≤ localBound b R :=
  mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (width_nonneg _ _) zero_le_one))
    (radius_nonneg b hR)

lemma incident_uniform (hb : 0 < b) (hR : 0 ≤ R) (hi : i ∈ range (n+1)) :
    incident b n R i ≤ localBound b R := by
  refine (incident_le hb hR hi).trans ?_
  have h₁ : 1/(mesh b n:ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast mesh_pos b n)).mpr (by exact_mod_cast mesh_pos b n)
  unfold localBound
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((rounded_upper b (mesh_pos b n) i).trans
      (add_le_add (width_antitone hb (Nat.zero_le i)) h₁)) (by norm_num)) (radius_nonneg b hR)

def quadratic (b n : ℕ) (R : ℝ) := (2*radius b R)^2 * squareBound b n

lemma incident_sq (hb : 0 < b) (n : ℕ) (hR : 0 ≤ R) :
    ∑ i ∈ range (n+1), (incident b n R i)^2 ≤ quadratic b n R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_rounded_sq hb n)
    (sq_nonneg (2*radius b R)))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  refine (pow_le_pow_left₀ (intensity_nonneg _ _ _ _) (incident_le hb hR hi) 2).trans ?_
  exact le_of_eq (by ring)

def fineBound (b n : ℕ) (R : ℝ) (k : ℕ) :=
  (2:ℝ)^k * (quadratic b n R + 4*k*(2*localBound b R) + 4*(k:ℝ)^2)^k

lemma short_restrict {S : Config} (hs : S ⊆ fineSet b n) (R : ℝ) :
    shortPart b n R S = S ∩ shortUniverse b n R := by
  ext i
  simp only [shortPart,shortUniverse,fineShort,mem_filter,mem_inter]
  exact ⟨fun h => ⟨h.1,hs h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem fine_moment (hb : 0 < b) (n : ℕ) (hR : 0 ≤ R) (k : ℕ) :
    (fineLaw b n).avg (fun S => (fineCost (index b n) (shortPart b n R S))^k) ≤
      fineBound b n R k := by
  have h := endpoint_moment (ends (index b n)) (base (mesh b n)) (shortUniverse b n R)
    (fun _ he => short_in_range he) (fun e _ => ends_card _ e) (localBound_nonneg b hR)
      (fun _ hi => incident_uniform hb hR hi) (incident_sq hb n hR) k
  have hs : shortUniverse b n R ⊆ fineSet b n := filter_subset _ _
  rw [← avg_bits_restrict _ hs] at h
  unfold fineCost fineBound
  simp only [mul_pow (2:ℝ)]
  rw [FiniteLaw.avg_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (le_of_eq ?_) h
  exact FiniteLaw.avg_congr _ fun S hS => by rw [short_restrict ((bits_atoms _).mp hS)]

/-- The active part of the whole-unit window ends at the rounded clock
of step `n+1`. -/
def active (b n : ℕ) := window 0 (mark b (mesh b n) (n+1))
def diagCost (b n : ℕ) (S : Config) : ℝ := (diagonal (index b n) (S ∩ active b n)).card

lemma active_subset (b n : ℕ) : active b n ⊆ fineSet b n :=
  window_mono le_rfl (mark_bound b (mesh_length b n) le_rfl)

lemma active_width (hb : 0 < b) (hi : i ∈ range (n+1)) :
    cellWidth (index b n) (mark b (mesh b n) (n+1)) (mesh b n) i =
      rounded b (mesh b n) i := by
  have he := (mark_strict hb (mesh_pos b n)).monotone
    (show i+1 ≤ n+1 from mem_range.mp hi)
  rw [cellWidth,index,code_fiber hb (mesh_pos b n) he,Nat.card_Ico,mark_succ,
    Nat.add_sub_cancel_left,rounded]

lemma active_diagonal (hb : 0 < b) (n : ℕ) :
    ∑ e ∈ diagonal (index b n) (active b n), (base (mesh b n) e:ℝ) ≤ squareBound b n := by
  have h (j) (hj : j < mark b (mesh b n) (n+1)) : index b n j < n+1 :=
    (code_lt hb (mesh_pos b n)).mpr hj
  refine (diagonal_mass (index b n) h (mesh b n)).trans ?_
  refine le_trans (le_of_eq ?_) (sum_rounded_sq hb n)
  exact sum_congr rfl fun i hi => by rw [active_width hb hi]

theorem diagonal_moments (hb : 0 < b) (n k : ℕ) :
    (fineLaw b n).avg (fun S => (diagCost b n S)^k) ≤ (squareBound b n + k)^k := by
  have h := diagonal_moment (index b n) (active b n) (mesh b n) k
  rw [← avg_bits_restrict _ (active_subset b n)] at h
  refine h.trans ?_
  exact pow_le_pow_left₀ (add_nonneg (sum_nonneg fun e _ => (base (mesh b n) e).property.1)
    (by positivity)) (add_le_add (active_diagonal hb n) le_rfl) _

end
end FirstBatch.IV.ClockGrid

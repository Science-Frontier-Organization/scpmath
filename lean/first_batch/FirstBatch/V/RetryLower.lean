import FirstBatch.V.RetryCharge
import FirstBatch.V.Geo

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval

namespace Retry

def perturb (b : ℝ) : Profile I where
  bias q := retryWeight b q/32
  meas := (meas_retryWeight b).div_const _
  small q := by
    have v := retryWeight_range b q
    rw [abs_le]
    constructor <;> linarith

theorem geometric : Geometric geoKernel := fun q _ hj => geo_hit_real q hj

def UniformHP (ν : Measure I) (f : History → ℝ) (r δ : ℝ) :=
  ∀ (P : Measure Latent) [IsProbabilityMeasure P], propensities P = ν →
    Accurate (experiment geoKernel P) (mean P) r δ f
def UniformRMS (ν : Measure I) (f : History → ℝ) (r : ℝ) :=
  ∀ (P : Measure Latent) [IsProbabilityMeasure P], propensities P = ν →
    Quadratic (experiment geoKernel P) (mean P) r f

variable (ν : Measure I) [IsProbabilityMeasure ν] (b : ℝ)
abbrev favorable := (perturb b).law ν
abbrev adverse := (perturb b).neg.law ν
theorem favorable_mean : mean (favorable ν b) = 1/2 + retryRate b ν / 32 := by
  rw [favorable,population_mean]
  exact congrArg (fun r => 1/2+r) (integral_div 32 (retryWeight b))
theorem adverse_mean : mean (adverse ν b) = 1/2 - retryRate b ν / 32 := by
  rw [adverse,other_mean]
  exact congrArg (fun r => 1/2-r) (integral_div 32 (retryWeight b))

variable {b}
theorem eq89 (hb : 0 < b) (x : Latent) :
    (x.1:ℝ) * (perturb b).information x ≤ 1/(64*b) := by
  refine (mul_le_mul_of_nonneg_left (lemma31 ((perturb b).small x.1)).2.2 x.1.2.1).trans ?_
  change (x.1:ℝ) * (16 * (retryWeight b x.1/32)^2) ≤ _
  calc
    _ = (x.1:ℝ)*retryWeight b x.1 ^ 2 / 64 := by ring
    _ ≤ (1/b)/64 := by gcongr; exact retryWeight_sq hb x.1
    _ = _ := by ring

namespace Policy

variable {f : History → ℝ} (a : Policy f) {B : ℝ}

def Works (ν : Measure I) (B : ℝ) := ∀ (P : Measure Latent) [IsProbabilityMeasure P],
  propensities P = ν → a.Expected (experiment geoKernel P) B

theorem eq810 (hb : 0 < b) (h : a.Expected (experiment geoKernel (favorable ν b)) B) :
    (a.selected geoKernel ν (perturb b)).relEntropy ≤ B/(64*b) := by
  rw [←mul_one_div B]
  exact a.chain geoKernel ν (perturb b) geometric (by positivity) (eq89 hb) h

variable {ν} {δ r : ℝ}
theorem eq811 (hb : 0 < B) (hd : 0 < δ) (hs : δ ≤ 1/10)
    (h : a.Works ν B) (g : UniformHP ν f r δ) :
    retryRate (B/confidenceLog δ) ν / 32 ≤ r := by
  let l := B/confidenceLog δ
  let p := perturb l
  have v : 0 < l := (Purchase.set_scale hb hd hs).1
  have k := h _ (marginal_law ν p)
  have hp := g _ (marginal_law ν p)
  have hn := g _ (marginal_law ν p.neg)
  rw [show mean (p.law ν) = _ from favorable_mean ν l] at hp
  rw [show mean (p.neg.law ν) = _ from adverse_mean ν l] at hn
  have e : B * (1/(64*l)) ≤ confidenceLog δ/64 := by
    rw [mul_one_div]; exact (Purchase.set_scale hb hd hs).2.le
  exact (a.selected geoKernel ν p).gap (a.stops geoKernel ν p k)
    (a.charge geoKernel ν p geometric (by positivity) (eq89 v) k) hd hs e
    a.output (a.reads geoKernel ν p) hp (within_push (signs_law geoKernel ν p) a.output hn)

theorem eq812 (hb : 0 < B) (hr : 0 ≤ r)
    (h : a.Works ν B) (g : UniformRMS ν f r) :
    retryRate B ν/32 ≤ √10*r := by
  let p := perturb B
  have k := h _ (marginal_law ν p)
  have hp := g _ (marginal_law ν p)
  have hn := g _ (marginal_law ν p.neg)
  rw [show mean (p.law ν) = _ from favorable_mean ν B] at hp
  rw [show mean (p.neg.law ν) = _ from adverse_mean ν B] at hn
  have e : B * (1/(64*B)) ≤ confidenceLog (1/10)/64 := by
    rw [show B*(1/(64*B)) = 1/64 by field_simp; ring]
    linarith [log_min (δ:=1/10) (by norm_num) le_rfl]
  exact (a.selected geoKernel ν p).gap_rms (a.stops geoKernel ν p k)
    (a.charge geoKernel ν p geometric (by positivity) (eq89 hb) k) e hr
    a.output (a.reads geoKernel ν p) hp (quadratic_push (signs_law geoKernel ν p) a.output hn)

#print axioms eq810
#print axioms eq811
#print axioms eq812
end Policy

end Retry

end
end FirstBatch.V

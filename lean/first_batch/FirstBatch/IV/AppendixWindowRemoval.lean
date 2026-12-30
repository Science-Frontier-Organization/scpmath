import FirstBatch.IV.AppendixWindowEvent
import FirstBatch.IV.AppendixWindow
import FirstBatch.IV.WindowRemoval

/-! # Lemma 5.2 and Appendix C.1–2, for any fixed h ≥ 8√b -/

open MeasureTheory Finset Filter Topology
open scoped Classical ENNReal

namespace FirstBatch.IV.Windows.Wide
noncomputable section
open Poisson ClockGrid

variable {Ω : Type*} {A : ℕ → Ω → Cloud} {b i j m n : ℕ}
  {z : Sample b × Ω} {h R : ℝ} {hb : 0 < b}

def Between (b i j r : ℕ) (h : ℝ) : Prop :=
  0 < r ∧ clock b (i+1) < r*h ∧ (r+1:ℝ)*h < clock b j

def Plenty (b i j : ℕ) (h R : ℝ) (F : ℕ → Prop) : Prop :=
  ∃ S : Finset ℕ, R/(16*h) ≤ S.card ∧ ∀ r ∈ S, Between b i j r h ∧ F r

/-- The number of whole windows between the two endpoint cells is at
least R/h − 4, without any probability assumption. -/
theorem whole_windows (hb : 0 < b) (hh : 2*height b ≤ h) (hl : Long b R i j) :
    ∃ S : Finset ℕ, R/h-4 ≤ S.card ∧ ∀ r ∈ S, Between b i j r h := by
  have hp := pos hb hh
  let d := ⌊R/h - 3⌋₊
  refine ⟨Ico (first b h i) (first b h i+d),?_,?_⟩
  · rw [Nat.card_Ico,Nat.add_sub_cancel_left]
    linarith [show R/h - 3 < (d:ℝ)+1 from Nat.lt_floor_add_one _]
  intro r hr
  obtain ⟨ha,he⟩ := mem_Ico.mp hr
  refine ⟨(Nat.succ_pos _).trans_le ha,?_,?_⟩
  · rw [← div_lt_iff₀ hp]
    exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr ha)
  have hd : 0 < d := by omega
  have hd' : (d:ℝ) ≤ R/h - 3 := Nat.floor_le (Nat.floor_pos.mp hd |>.trans' zero_le_one)
  have ht : ((d:ℝ)+3)*h ≤ R := (le_div_iff₀ hp).mp (by linarith)
  have hf : ((first b h i:ℝ)-2)*h < clock b (i+1) := by
    rw [← lt_div_iff₀ hp,first,Nat.cast_succ]
    linarith [Nat.ceil_lt_add_one (div_nonneg (clock_nonneg b (i+1)) hp.le)]
  have ht' := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (show r+1 ≤ first b h i+d from he)) hp.le
  rw [Nat.cast_add (first b h i),Nat.cast_succ] at ht'
  have hw := width_antitone hb (Nat.zero_le i)
  rw [width] at hw
  linarith [hl.2,show height b = 2 * width b 0 from rfl]

/-- On one event the two models have enough occupied physical windows,
strictly between every pair of long endpoints, in every prefix. Both
kinds of witnesses survive every choice of long-interval deletions. -/
theorem occupied_windows (hh : 2*height b ≤ h) (hz : z ∈ event hb A n h R)
    (hc : coherent A z.2) (hl : Long b R i j) (hj : j ≤ m+1) (hm : m ≤ n) :
    Plenty b i j h R (fun r => ∃ w ∈ slots b m,
      r*h ≤ clock b (z.1 w).val ∧ clock b (w.1+1) < (r+1:ℝ)*h ∧ ¬ discLong z.1 R w) ∧
    Plenty b i j h R (fun r => ∃ x ∈ cloudPrefix A b m z.2,
      r*h ≤ x.1 ∧ x.1 < x.2 ∧ x.2 < (r+1:ℝ)*h ∧ ¬ cloudLong b R x) := by
  have hi : i ≤ n := by have := hl.1; omega
  have hp := pos hb hh
  have hk := k_ge hp hz.2.1
  have hwhole (r) (hr : r ∈ block b h R i) : Between b i j r h :=
    ⟨active hr,lower hp hr,upper hb hh hz.2.1 hl hr⟩
  constructor
  · refine ⟨occupied (tested (discHit hb) b h) z.1 (block b h R i),
      hk.trans (Nat.cast_le.mpr (hz.2.2.1 i hi)),?_⟩
    intro r hr
    obtain ⟨hr,hit⟩ := mem_filter.mp hr
    have hw := hwhole r hr
    obtain ⟨w,hw'⟩ := disc_fits (sub_pos hb hh hw.1) hit
    have ho : clock b (w.1+1) < (r+1:ℝ)*h :=
      (clock_mono b hw'.2.le).trans_lt (sub_right hb hh r)
    have ht : w.1+1 < j := (clock_strict hb).lt_iff_lt.mp (ho.trans hw.2.2)
    exact ⟨hw,w,(mem_slots _ _ _).mpr (by omega),
      (sub_left hb h r).trans (clock_mono b hw'.1),ho,fits_short hz.1.1 hb hw'⟩
  · refine ⟨occupied (tested (cloudHit A b) b h) z.2 (block b h R i),
      hk.trans (Nat.cast_le.mpr (hz.2.2.2 i hi)),?_⟩
    intro r hr
    obtain ⟨hr,hit⟩ := mem_filter.mp hr
    have hw := hwhole r hr
    have hu := (sub_right hb hh r).trans (hw.2.2.trans_le (clock_mono b hj))
    have hn : wall b (sub b h r + 1) < horizon b m := by linarith [horizon_ge b m]
    obtain ⟨x,hx,ht⟩ := (cloudHit_eq hc hn).mp hit
    exact ⟨hw,x,mem_filter.mpr ⟨hx,(clock_nonneg _ _).trans ht.1,ht.2.1,ht.2.2.trans hu.le⟩,
      (sub_left hb h r).trans ht.1,ht.2.1,ht.2.2.trans_lt (sub_right hb hh r),
      tile_short hb hz.1.1 ht⟩

variable [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Measure (Sample b × Ω)}

theorem removal (p : Process P A volume) (hb : 0 < b) (hh : 2*height b ≤ h)
    (hT : ∀ n, ExactCoupling b P (T n)) (n : ℕ) (R : ℝ) :
    ∀ᵐ z ∂T n, ∀ m ≤ n, ∀ D ⊆ slots b m, (∀ s ∈ D, discLong z.1 R s) →
    ∀ E ⊆ cloudPrefix A b m z.2, (∀ x ∈ E, cloudLong b R x) →
    let total := loss (sep (pointerArc (history z.1))) (slots b m) D +
      loss pairwiseFit (cloudPrefix A b m z.2) E
    (z ∈ event hb A n h R → total ≤ ((D.card:ℝ)+E.card) * (1/2:ℝ)^(R/(16*h))) ∧
    total ≤ charge hb A n R z ∧
    ∀ G ⊆ cloudPrefix A b m z.2 \ E, (∀ x ∈ G, diagonal b x) →
      loss pairwiseFit (cloudPrefix A b m z.2 \ E) G ≤ diagCost A b n z.2 := by
  filter_upwards [Windows.removal p hb hT n R] with z hz
  intro m hm D hd hL E he hM
  obtain ⟨h₁,h₂,h₃⟩ := hz m hm D hd hL E he hM
  refine ⟨fun ho => (h₁ ho.1).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)),h₂,h₃⟩
  have hp := height_pos hb
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    (div_le_div_of_nonneg_left (by linarith [ho.2.1]) (by positivity) (by linarith))

theorem lemma52 [IsProbabilityMeasure P] (q : Process P A volume) (hb : 0 < b)
    (hh : 2*height b ≤ h) (hT : ∀ n, ExactCoupling b P (T n)) {p : ℝ} (hp : 1 ≤ p) :
    (∀ n, 0 < n → (T n).real (event hb A n h (radius n))ᶜ ≤
      8*(n:ℝ)^2*Real.exp (-(radius n / (32*h)))) ∧
    (∀ n, MemLp (charge hb A n (radius n)) (ENNReal.ofReal p) (T n)) ∧
    (∀ K : ℝ, Tendsto (fun n : ℕ => (n:ℝ)^K *
      (eLpNorm (charge hb A n (radius n)) (ENNReal.ofReal p) (T n)).toReal)
      atTop (𝓝 0)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, MemLp (diagCost A b n) (ENNReal.ofReal p) P ∧
      eLpNorm (diagCost A b n) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C * (1+Real.log (n+2))) :=
  ⟨fun n hn => equationC7 q (hT n) hb hh hn _,(Windows.lemma52 q hb hT hp).2⟩

end
end FirstBatch.IV.Windows.Wide

import FirstBatch.III.Profiles

/-! # Proposition 2 and the linear program for counting separations -/

noncomputable section
open Finset
namespace FirstBatch.III.Adjacent
open Local

variable {n : ℕ}

def rise (u v : Pair) : ℕ := if read 2 u = 0 ∧ read 2 v = 1 then 1 else 0

def count (s : States n) : ℕ := r (paths n s).1 (paths n s).2

def Pure (w : Law (States n)) : Prop := ∀ s, 0 < w s → count s = 0

def pureConstraints (H : Tables n) (φ : Profile n) : Prop :=
  (∀ i, φ i ∈ interval (H.p₀ i) (H.p₁ i)) ∧
  ∀ j : Fin n, φ j.castSucc - φ j.succ ∈ interval (H.a₀ j) (H.a₁ j)

theorem count_eq_sum (s : States n) :
    count s = ∑ j : Fin n, rise (s j.castSucc) (s j.succ) := by
  have hh : ∀ a b : Bit, a + b = 1 ↔ a ≠ b := by decide
  rw [count,separation_sum,Fin.sum_univ_succ]
  simp [prev,← Fin.succ_castSucc,paths,rise,read_two,bit_eq_zero,hh]

/-- Each stage is a binary response function on the preceding output and
the unit's type. The assignment is absent from these functions. -/
theorem pure_functions (w : Law (States n)) :
    Pure w ↔ ∃ f : Fin (n+1) → Bit → States n → Bit,
      ∀ s, 0 < w s → ∀ i, f i (prev 0 (paths n s).1 i) s = (s i).1 ∧
        f i (prev 1 (paths n s).2 i) s = (s i).2 := by
  constructor
  · intro hp
    have h (s) : ∃ g : Fin (n+1) → Bit → Bit,
        0 < w s → ∀ i, g i (prev 0 (paths n s).1 i) = (s i).1 ∧
        g i (prev 1 (paths n s).2 i) = (s i).2 := by
      by_cases h : 0 < w s
      · obtain ⟨a,ha⟩ := (pure_realization ..).mpr (hp s h)
        refine ⟨fun i b => a i b 0, fun _ i => ?_⟩
        simpa using ha i
      · exact ⟨fun _ _ => 0, fun hs => False.elim (h hs)⟩
    choose g hg using h
    exact ⟨fun i b s => g s i b,hg⟩
  · rintro ⟨f,hf⟩ s hs
    exact (pure_realization ..).mp ⟨fun i b _ => f i b s,hf s hs⟩

theorem rise_real (u v : Pair) :
    (rise u v : ℝ) = (bitMass (read 2 (u+v)) - bitMass (read 2 u) + bitMass (read 2 v))/2 := by
  unfold rise
  rw [read_add]
  rcases bit_cases (read 2 u) with hu | hu <;>
    rcases bit_cases (read 2 v) with hv | hv <;> norm_num [hu,hv,bitMass,bit_double]

/-- Exact probability of a separation at the successor of index j. -/
theorem mean_rise (w : Law (States n)) (j : Fin n) :
    w.mean (fun s => (rise (s j.castSucc) (s j.succ) : ℝ)) =
    (omega w j - phi w j.castSucc + phi w j.succ)/2 := by
  simp only [rise_real,omega,phi,stage,edge,means,Law.mean_map]
  simp only [Law.mean, div_eq_mul_inv, ← mul_assoc, ← sum_mul, mul_add,mul_sub,sum_add_distrib,
    sum_sub_distrib]

def objective (φ : Profile n) (ω : Changes n) : ℝ :=
  ∑ j : Fin n, (ω j - φ j.castSucc + φ j.succ)/2

theorem mean_count (w : Law (States n)) :
    w.mean (fun s => (count s : ℝ)) = objective (phi w) (omega w) := by
  unfold objective
  simp only [← mean_rise,Law.mean,count_eq_sum,Nat.cast_sum,mul_sum]
  rw [sum_comm]

theorem pure_iff_zero (w : Law (States n)) :
    Pure w ↔ w.mean (fun s => (count s : ℝ)) = 0 := by
  constructor
  · intro h
    rw [w.mean_congr (g := fun _ => 0) (fun s hs => by simp [h s hs]), Law.mean_const]
  · intro h s hs
    by_contra hne
    have hpos : 0 < w s * (count s : ℝ) := mul_pos hs (by exact_mod_cast Nat.pos_of_ne_zero hne)
    have hle : w s * (count s : ℝ) ≤ w.mean (fun t => (count t : ℝ)) :=
      single_le_sum (f := fun t => w t * (count t : ℝ))
        (fun i _ => mul_nonneg (w.nonneg i) (by positivity)) (mem_univ s)
    exact (hpos.trans_le (hle.trans_eq h)).false

theorem pure_iff_diff (w : Law (States n)) :
    Pure w ↔ ∀ j : Fin n, omega w j = phi w j.castSucc - phi w j.succ := by
  rw [pure_iff_zero,mean_count,objective]
  have hn (j : Fin n) : 0 ≤ (omega w j - phi w j.castSucc + phi w j.succ)/2 := by
    rw [← mean_rise]
    exact w.mean_nonneg fun _ => Nat.cast_nonneg _
  rw [sum_eq_zero_iff_of_nonneg (fun j _ => hn j)]
  simp only [mem_univ,forall_true_left]
  exact forall_congr' fun _ => by constructor <;> intro <;> linarith

/-- Equation (6), both directions, including a single-stage chain. -/
theorem proposition2 {H : Tables n} (hc : Consistent H) (φ : Profile n) :
    (∃ w, report w = H ∧ phi w = φ ∧ Pure w) ↔ pureConstraints H φ := by
  constructor
  · rintro ⟨w,rfl,rfl,hp⟩
    have h := report_admissible w
    exact ⟨h.1,fun j => (pure_iff_diff w).mp hp j ▸ (h.2 j).1⟩
  · rintro ⟨hf,hd⟩
    let ω : Changes n := fun j => φ j.castSucc - φ j.succ
    have ha (j : Fin n) : ω j ∈ interval (φ j.castSucc) (φ j.succ) := by
      have h₀ := (interval_bounds (hf j.succ)).1
      have h₁ := (interval_bounds (hf j.castSucc)).2
      have h₂ := (interval_bounds (hd j)).1
      unfold ω
      rw [interval_iff]
      exact ⟨le_rfl,by linarith,by linarith,by linarith⟩
    obtain ⟨w,hw,hφ,hω⟩ := (attainable_iff hc φ ω).mpr ⟨hf,fun j => ⟨hd j,ha j⟩⟩
    refine ⟨w,hw,hφ,(pure_iff_diff w).mpr ?_⟩
    rw [hω,hφ]
    exact fun _ => rfl

/-- The linear program describes *every* attainable mean, so in particular
its optimum agrees with the least possible count over all completions. -/
theorem count_range {H : Tables n} (hc : Consistent H) :
    {v : ℝ | ∃ w, report w = H ∧ w.mean (fun s => (count s : ℝ)) = v} =
    {v : ℝ | ∃ φ ω, admissible H φ ω ∧ objective φ ω = v} := by
  ext v
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact ⟨_,_,report_admissible w,(mean_count w).symm⟩
  · rintro ⟨φ,ω,h,rfl⟩
    obtain ⟨w,hw,rfl,rfl⟩ := (attainable_iff hc φ ω).mpr h
    exact ⟨w,hw,mean_count _⟩

end FirstBatch.III.Adjacent

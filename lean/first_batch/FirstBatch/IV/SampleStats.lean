import FirstBatch.IV.SampleBox

namespace FirstBatch.IV.Checks.Sample
open Real
noncomputable section

/-! The integer checks control sums and sums of squares. Each row records
one exact outcome, and three auxiliary integers used only by the verifier. -/

def checked (l : List Row) (a b c : ℕ) : Bool :=
  l.all Row.check && decide (l.length = 256 ∧
    (l.map (fun r => r.j)).sum = a ∧ (l.map (fun r => r.j^2)).sum = b ∧
    (l.map (fun r => (r.j+3)^2)).sum = c)

def logSum (l : List Row) : ℝ := (l.map (fun r => log r.n)).sum
def logSquares (l : List Row) : ℝ := (l.map (fun r => (log r.n)^2)).sum
def mean (l : List Row) : ℝ := logSum l / l.length
def sampleVariance (l : List Row) : ℝ :=
  (l.map (fun r => (log r.n - mean l)^2)).sum / ((l.length:ℝ)-1)

lemma centered (l : List Row) (x : ℝ) :
    (l.map (fun r => (log r.n - x)^2)).sum =
    logSquares l - 2*x*logSum l + l.length*x^2 := by
  induction l with
  | nil => simp [logSquares,logSum]
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [logSum,logSquares,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    ring

lemma rectangle (l : List Row) (h : l.all Row.check = true) :
    Nat.cast (R := ℝ) (l.map (fun r => r.j)).sum ≤ 10^10 * logSum l ∧
    10^10 * logSum l ≤ Nat.cast (R := ℝ) (l.map (fun r => r.j)).sum + 3*l.length ∧
    Nat.cast (R := ℝ) (l.map (fun r => r.j^2)).sum ≤ 10^20 * logSquares l ∧
    10^20 * logSquares l ≤ Nat.cast (R := ℝ) (l.map (fun r => (r.j+3)^2)).sum := by
  induction l with
  | nil => simp [logSum,logSquares]
  | cons a l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have g := Row.bound h.1
    obtain ⟨w,x,y,z⟩ := ih h.2
    have p := Nat.cast_nonneg (α:=ℝ) a.j
    have u := pow_le_pow_left₀ p g.1 2
    have v := pow_le_pow_left₀ (p.trans g.1) g.2 2
    simp only [logSum,logSquares,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at *
    refine ⟨?_,?_,?_,?_⟩
    · linarith only [w,g]
    · linarith only [x,g]
    · linarith only [y,u]
    · linarith only [z,v]

lemma stats {l : List Row} {a b c : ℕ} (h : checked l a b c = true) :
    a / (256*10^10 : ℝ) ≤ mean l ∧ mean l ≤ ((a:ℝ)+768)/(256*10^10) ∧
    (256 * (b:ℝ) - ((a:ℝ)+768)^2) / (256*255*10^20) ≤ sampleVariance l ∧
    sampleVariance l ≤ (256*(c:ℝ) - (a:ℝ)^2) / (256*255*10^20) := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hv,hn,ha,hb,hc⟩ := h
  have g := rectangle l hv
  rw [ha,hb,hc,hn] at g
  norm_num only [Nat.cast_ofNat] at g
  obtain ⟨u,v,w,x⟩ := g
  have p := Nat.cast_nonneg (α:=ℝ) a
  have y := pow_le_pow_left₀ p u 2
  have z := pow_le_pow_left₀ (p.trans u) v 2
  unfold sampleVariance
  rw [centered]
  unfold mean
  rw [hn]
  norm_num only [Nat.cast_ofNat]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [u]
  · linarith only [v]
  · linarith only [w,z]
  · linarith only [x,y]

end
end FirstBatch.IV.Checks.Sample

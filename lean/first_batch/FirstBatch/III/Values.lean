import FirstBatch.III.Examples

/-! # Numerical cases, the figure and the first-differences encoding -/

noncomputable section
namespace FirstBatch.III.Examples
open Finset
variable {d n : ℕ}

/-- The first d difference coordinates. The final appended bit is omitted. -/
def deltaMap (d : ℕ) : Word d →ₗ[Bit] Word d where
  toFun x i := difference d x i.castSucc
  map_add' x y := by simp [funext_iff]
  map_smul' s x := by simp [funext_iff]

theorem parity_deltaMap (x : Word d) : parity (deltaMap d x) = D 0 x (Fin.last d) := by
  have h := parity_D 0 x
  rw [parity,Fin.sum_univ_castSucc,bit_eq_zero] at h
  exact h

theorem delta_injective (d : ℕ) : Function.Injective (deltaMap d) := by
  intro x y h
  apply D_injective 0
  funext i
  cases i using Fin.lastCases with
  | last => rw [← parity_deltaMap,h,parity_deltaMap]
  | cast j => exact congrFun h j

def delta (d : ℕ) : Encoding d :=
  LinearEquiv.ofBijective (deltaMap d)
    ⟨delta_injective d,Finite.injective_iff_surjective.mp (delta_injective d)⟩

theorem delta_first (x : Word (n+1)) : delta (n+1) x 0 = x 0 := by
  change D 0 x (0 : Fin (n+1)).castSucc = _
  rw [D,Pi.add_apply,append_cast,Fin.castSucc_zero,prepend_zero,zero_add]

theorem delta_next (x : Word (n+1)) (j : Fin n) :
    delta (n+1) x j.succ = x j.castSucc + x j.succ := by
  change D 0 x j.succ.castSucc = _
  rw [D,Pi.add_apply,append_cast,← Fin.succ_castSucc,prepend_succ]

theorem parity_delta (x : Word (n+1)) : parity (delta (n+1) x) = x (Fin.last n) := by
  change parity (deltaMap _ x) = _
  rw [parity_deltaMap,D,Pi.add_apply,show Fin.last (n+1) = (Fin.last n).succ by rfl]
  rw [show append x 0 (Fin.last n).succ = 0 from Fin.snoc_last ..]
  rw [prepend_succ,add_zero]

theorem dimension_delta (n : ℕ) : dimension (delta (n+1)) = n := by
  have h (i : Fin (n+2)) : mask (delta (n+1)) i = 1 ↔ i = Fin.last (n+1) := by
    rw [mask,parity_delta,pref,Fin.val_last]
    simp only [Fin.ext_iff,Fin.val_last]
    split <;> simp <;> omega
  have h₁ : blockSize (delta (n+1)) 1 = 1 := by
    have he : univ.filter (fun i => mask (delta (n+1)) i = 1) = {Fin.last (n+1)} := by
      ext i
      simp [h]
    rw [blockSize,he,card_singleton]
  have h₂ := blockSize_sum (delta (n+1))
  unfold dimension
  omega

theorem gamma_one : gamma 1 = 1 := by
  have h := gamma_hamming (n := 1) (m := 1) (by decide)
  have h' := gamma_pos 1
  omega

theorem gamma_two : gamma 2 = 2 := by
  have h := gamma_step 1
  change gamma 2 ≤ _ at h
  rw [gamma_one] at h
  have h' := gamma_volume 2
  omega

theorem gamma_three : gamma 3 = 2 := by
  have h := gamma_hamming (n := 3) (m := 2) (by decide)
  have h' := gamma_volume 3
  omega

theorem gamma_seven : gamma 7 = 16 := by
  have h := gamma_hamming (n := 7) (m := 3) (by decide)
  have h' := gamma_volume 7
  omega

theorem small_values :
    Λ 1 = 0 ∧ Λ 2 = 1/2 ∧ Λ 3 = 1/2 ∧ Λ 4 = 1/2 ∧ Λ 6 = 3/4 ∧ Λ 7 = 3/4 ∧ Λ 15 = 7/8 := by
  norm_num [Λ,loss,gamma_one,gamma_two,gamma_three,gamma_seven]

theorem recoding_four (c : Cost) :
    IsGreatest (gaps (@table 4) c 1) (1/2) ∧
    IsGreatest (gaps (reported (delta 4)) c 1) (3/4) := by
  have h := (corollary4 (by decide) (delta 4) c 1).1
  rw [dimension_delta 3] at h
  constructor
  · simpa [small_values.2.2.2.1] using theorem1_max (d := 4) (by decide) c 1
  · norm_num [loss,gamma_three] at h
    exact h

/-- Figure 1. The two highlighted antipodes constitute a minimum cover. -/
theorem antipodes : Dominates ({0,![1,1,1]} : Finset (Word 3)) ∧
    ({0,![1,1,1]} : Finset (Word 3)).card = gamma 3 := by
  constructor
  · intro t
    have h : ∀ i j k : Bit, Near (![i,j,k] : Word 3) 0 ∨ Near (![i,j,k] : Word 3) ![1,1,1] := by
      unfold Near
      decide
    have ht : (![t 0,t 1,t 2] : Word 3) = t := by
      funext i
      rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl|rfl|rfl <;> rfl
    have hz := h (t 0) (t 1) (t 2)
    rw [ht] at hz
    exact hz.elim (fun h => ⟨_,by simp,h⟩) (fun h => ⟨_,by simp,h⟩)
  · rw [gamma_three]
    decide

def row (t c : Word 3) (v₁ v₀ v : Word 4) (k : ℕ) : Prop :=
  extend 1 t = v₁ ∧ extend 0 c = v₀ ∧ extend 0 t = v ∧
    hammingDist v₁ v₀ = 1 ∧ 1 + hammingDist v₀ v = 1 + 2*k

theorem figure_one :
    row ![0,0,0] 0          ![1,0,0,0] ![0,0,0,0] ![0,0,0,0] 0 ∧
    row ![1,0,0] 0          ![0,1,0,0] ![0,0,0,0] ![1,1,0,0] 1 ∧
    row ![1,1,0] ![1,1,1] ![1,1,1,0] ![1,1,1,1] ![0,1,1,0] 1 ∧
    row ![1,1,1] ![1,1,1] ![0,1,1,1] ![1,1,1,1] ![1,1,1,1] 0 := by
  unfold row
  decide

theorem number_blocked {T : Type} [Fintype T] [Nonempty T] (A : Construction d T) :
    ((univ.filter fun t => r (A.x t) (A.y₁ t) ≠ 0).card : ℝ) =
      A.rate * Fintype.card T := by
  rw [Construction.rate,Construction.q₁,Law.mean_map,Law.mean_uniform,
    div_mul_cancel₀ _ (by positivity),card_filter,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := A.small (A.y₁ i)
  rw [A.exact_one]
  rcases show A.blocked (A.y₁ i) = 0 ∨ A.blocked (A.y₁ i) = 1 by omega with he | he <;> simp [he]

/-- The finite set of units in the fifteen-stage example is the common
uniform seed of (10). This counts actual exceptions in the pairing. -/
theorem fifteen :
    ∃ a, ∃ A : Construction 15 (Seed a 7),
      Fintype.card (Seed a 7) = 16384 ∧
      (univ.filter fun t => r (A.x t) (A.y₁ t) ≠ 0).card = 14336 ∧
      A.q₀ = parityLaw 15 0 ∧ A.q₁ = parityLaw 15 1 ∧
      η A.p A.q₀ = 0 ∧ η A.p A.q₁ = 7/8 := by
  obtain ⟨a,A,hc,h₀,h₁,hr⟩ := original_construction (d := 15) (by decide)
  rw [small_values.2.2.2.2.2.2] at hr
  have ht : Fintype.card (Seed a 7) = 16384 := hc
  refine ⟨a,A,ht,?_,h₀,h₁,?_,?_⟩
  · have he := number_blocked A
    rw [hr,hc] at he
    norm_num [N] at he
    exact_mod_cast he
  · simpa using A.attain Cost.exception 0
  · simpa [hr] using A.attain Cost.exception 1

end FirstBatch.III.Examples

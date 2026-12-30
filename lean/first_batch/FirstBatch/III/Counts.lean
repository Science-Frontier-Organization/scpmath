import FirstBatch.III.Population

/-! # Exact storage with equal weights (proposition 6) -/

noncomputable section
namespace FirstBatch.III
variable {d K b : ℕ}

def widths (K d : ℕ) (c : Cost) : Set ℝ :=
  {s | ∃ p q q' : Law (Word d), Population K p ∧ Population K q ∧ Population K q' ∧
    table q = table q' ∧ |F c p q' - F c p q| = s}

theorem population_width (hd : 1 ≤ d) (hK : 1 ≤ K) (c : Cost) :
    IsGreatest (widths K d c) ((((K / N d : ℕ) : ℝ) * N d / K) * Λ d) := by
  constructor
  · obtain ⟨p,q,hp,hq,ht,hf⟩ := population_family hd hK
    let j := Fin.last (K / N d)
    refine ⟨p, q 0, q j, hp, hq 0, hq j, (ht j).symm, ?_⟩
    rw [hf, hf]
    have hl : 0 ≤ Λ d := loss_nonneg _
    simp only [j, Fin.val_last, Fin.val_zero, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    exact abs_of_nonneg (mul_nonneg (by positivity) hl)
  · rintro _ ⟨p,q,q',_,hq,hq',ht,rfl⟩
    obtain ⟨j,hj,hb⟩ := population_step hd hq hq' ht
    have hu := F_lipschitz hd c p ht
    rw [← table_tv hd ht, mul_comm] at hu
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ (loss_nonneg _))
    rw [le_div_iff₀ (by positivity : (0:ℝ) < K), hj]
    exact_mod_cast Nat.mul_le_mul_right (N d) hb

def rank (K : ℕ) (q : Law (Word d)) : Fin (K / N d + 1) := by
  let x := (θ q).val * K / N d
  have hn : (0:ℝ) < N d := by exact_mod_cast N_pos d
  have h0 : 0 ≤ x := div_nonneg (mul_nonneg (θ q).2.1 (Nat.cast_nonneg _)) hn.le
  refine ⟨⌊x⌋₊, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (N_pos d)).mpr ?_)⟩
  have he := (le_div_iff₀ hn).mp (Nat.floor_le h0)
  have hu : (⌊x⌋₊:ℝ) * N d ≤ K :=
    he.trans (by simpa using mul_le_mul_of_nonneg_right (θ q).2.2 (Nat.cast_nonneg (α := ℝ) K))
  exact_mod_cast hu

/-- The floor of the odd count divided by N uniquely identifies an admissible table. -/
theorem rank_unique (hd : 1 ≤ d) (hK : 1 ≤ K) {p q : Law (Word d)}
    (hp : Population K p) (hq : Population K q) (ht : table p = table q)
    (hr : rank K p = rank K q) : p = q := by
  let x := (θ p).val * K / N d
  let y := (θ q).val * K / N d
  have hn : (0:ℝ) < N d := by exact_mod_cast N_pos d
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (θ p).2.1 (Nat.cast_nonneg _)) hn.le
  have hy : 0 ≤ y := div_nonneg (mul_nonneg (θ q).2.1 (Nat.cast_nonneg _)) hn.le
  have he : ⌊x⌋₊ = ⌊y⌋₊ := congrArg Fin.val hr
  have hs : |y - x| < 1 := by
    have hfloor : (⌊x⌋₊ : ℝ) = (⌊y⌋₊ : ℝ) := by rw [he]
    exact abs_sub_lt_iff.mpr ⟨by linarith [Nat.lt_floor_add_one y, Nat.floor_le hx],
      by linarith [Nat.lt_floor_add_one x, Nat.floor_le hy]⟩
  obtain ⟨j,hj,_⟩ := population_step hd hp hq ht
  have hdif : |y - x| = (j : ℝ) := by
    unfold x y
    rw [← sub_div, ← sub_mul, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast,
      ← table_tv hd ht, hj, mul_div_cancel_right₀ _ hn.ne']
  rw [hdif] at hs
  have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast hs : j < 1))
  rw [hj0, Nat.cast_zero, zero_mul, table_tv hd ht] at hj
  apply table_unique hd ht
  have hθ := (mul_eq_zero.mp hj).resolve_right (by positivity)
  exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hθ)).symm

/-- A deterministic fixed-length encoder with all reports available to the decoder. -/
def CanSend (K d b : ℕ) (c : Cost) : Prop :=
  ∃ enc : Law (Word d) → Law (Word d) → Word b,
  ∃ dec : Law (Word d) → (Fin d → Word d → ℝ) → Word b → ℝ,
    ∀ p q, Population K p → Population K q → dec p (table q) (enc p q) = F c p q

theorem canSend_of_capacity (hd : 1 ≤ d) (hK : 1 ≤ K) (c : Cost)
    (hb : K / N d + 1 ≤ 2 ^ b) : CanSend K d b c := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (K / N d + 1)) ≤ Fintype.card (Word b) by simpa)
  let enc := fun q : Law (Word d) => e (rank K q)
  let good := fun D m => ∃ q : Law (Word d), Population K q ∧ table q = D ∧ enc q = m
  refine ⟨fun _ => enc, fun p D m => if h : good D m then F c p h.choose else 0, ?_⟩
  intro p q _ hq
  have hh : good (table q) (enc q) := ⟨q,hq,rfl,rfl⟩
  simp only [dif_pos hh]
  obtain ⟨hp',ht,he⟩ := hh.choose_spec
  rw [rank_unique hd hK hp' hq ht (e.injective he)]

theorem capacity_of_canSend (hd : 2 ≤ d) (hK : 1 ≤ K) (c : Cost)
    (hb : CanSend K d b c) : K / N d + 1 ≤ 2 ^ b := by
  obtain ⟨p,q,hp,hq,ht,hf⟩ := population_family (by omega : 1 ≤ d) hK
  obtain ⟨enc,dec,hdec⟩ := hb
  have hinj : Function.Injective (fun j => enc p (q j)) := by
    intro i j he
    have eq : F c p (q i) = F c p (q j) := by
      rw [← hdec _ _ hp (hq i), ← hdec _ _ hp (hq j), ht i, ht j]
      exact congrArg (dec p (table (q 0))) he
    rw [hf, hf] at eq
    have hn : (0:ℝ) < N d := by exact_mod_cast N_pos d
    have hΛ := lambda_pos hd
    have hz : ((i.val:ℝ) - j.val) * ((N d:ℝ) / K * Λ d) = 0 := by
      linear_combination eq
    have hi := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))
    exact Fin.ext (by exact_mod_cast hi)
  simpa using Fintype.card_le_of_injective _ hinj

theorem send_iff (hd : 2 ≤ d) (hK : 1 ≤ K) (c : Cost) :
    CanSend K d b c ↔ Nat.clog 2 (K / N d + 1) ≤ b := by
  rw [← Nat.le_pow_iff_clog_le (by decide : 1 < 2)]
  exact ⟨capacity_of_canSend hd hK c, canSend_of_capacity (by omega) hK c⟩

theorem trivial_send (K : ℕ) (c : Cost) : CanSend K 1 0 c :=
  ⟨fun _ _ => 0, fun _ _ _ => 0, fun p q _ _ => (F_one c p q).symm⟩

/-- Both parts of proposition 6, including the degenerate one-stage case. -/
theorem proposition6 (hd : 1 ≤ d) (hK : 1 ≤ K) (c : Cost) :
    IsGreatest (widths K d c) ((((K / N d : ℕ) : ℝ) * N d / K) * Λ d) ∧
    IsLeast {b | CanSend K d b c} (if d = 1 then 0 else Nat.clog 2 (K / N d + 1)) := by
  refine ⟨population_width hd hK c, ?_⟩
  by_cases he : d = 1
  · subst d
    exact ⟨trivial_send K c, fun b _ => Nat.zero_le b⟩
  · rw [if_neg he]
    have h : 2 ≤ d := by omega
    exact ⟨(send_iff h hK c).mpr le_rfl, fun _ hb => (send_iff h hK c).mp hb⟩

end FirstBatch.III

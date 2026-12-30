import FirstBatch.I.FlatJukna
import FirstBatch.I.Entropy

/-!
# I, Theorem 3 and Corollary 17 on actual N-bit inputs

The state count is the finite cardinality of the state type. The two
numerators and the denominator are cardinalities of subtypes of the
full Boolean cube. All lengths from 2M+1 are covered.
-/
namespace FirstBatch.I.Flat
open Phase6B Phase6B.Semantic Phase6B.Boolean Phase6B.Ports Phase6B.Explicit
open Phase6B.Segments Phase6B.Eight Phase6B.Frequency Phase6B.Volume Phase7B
noncomputable section

variable {n k : ℕ} {κ : ℝ} {Q : Type} [Finite Q]

theorem pool (Q : Type) [Finite Q] :
    ∃ qs : List Q, (∀ q, q ∈ qs) ∧ qs.length = Nat.card Q := by
  letI := Fintype.ofFinite Q
  exact ⟨Finset.univ.toList,fun q => by simp,by simp [Nat.card_eq_fintype_card]⟩

theorem exponential (hn : 2*step+1 ≤ n) (G : Graph (Fin n) Q)
    (rel : Reliable G (f n)) (size : Nat.card Q ≤ 2^(4*units n)) :
    2^(16*units n) * X G ≤ Y n := by
  obtain ⟨hu,hp,e⟩ := exact_layout hn
  obtain ⟨qs,hq,eq⟩ := pool Q
  rw [X_eq_select hn hp e,Y_eq_domain hn hp e]
  exact (FirstBatch.I.theorem3 hu hp (relabel e G)
    ((reliable_relabel hn hp e G).mp rel) qs hq).2.1 (eq.trans_le size)

theorem reread_exponential (hn : 2*step+1 ≤ n) (G : Graph (Fin n) Q)
    (rel : Reliable G (f n)) (size : Nat.card Q ≤ 2^(4*units n))
    (pos : 0 < κ) (one : κ ≤ 1) (entropy : H₂ κ + κ < 1 / (8 * (block : ℝ)))
    (hk : (k : ℝ) ≤ κ * width (units n)) :
    2^(16*units n) * Xk G k ≤ Y n := by
  obtain ⟨hu,hp,e⟩ := exact_layout hn
  obtain ⟨qs,hq,eq⟩ := pool Q
  rw [Xk_eq_select hn hp e,Y_eq_domain hn hp e]
  exact (FirstBatch.I.corollary17 pos one entropy hk hu hp (relabel e G)
    ((reliable_relabel hn hp e G).mp rel) qs hq).1 (eq.trans_le size)

theorem reread_display (hn : 2*step+1 ≤ n) (G : Graph (Fin n) Q)
    (rel : Reliable G (f n)) (size : Nat.card Q ≤ 2^(4*units n))
    (pos : 0 < κ) (one : κ ≤ 1) (entropy : H₂ κ + κ < 1 / (8 * (block : ℝ)))
    (hk : (k : ℝ) ≤ κ * width (units n)) :
    (Xk G k : ℝ) / Y n ≤ (2:ℝ) ^ (1 - 60 * (units n : ℝ)) +
      (2:ℝ) ^ (6 + block - (24 - 64*κ) * (units n : ℝ)) := by
  obtain ⟨hu,hp,e⟩ := exact_layout hn
  obtain ⟨qs,hq,eq⟩ := pool Q
  rw [Xk_eq_select hn hp e,Y_eq_domain hn hp e]
  exact FirstBatch.I.corollary17_display pos one entropy hk hu (relabel e G)
    ((reliable_relabel hn hp e G).mp rel) qs hq (eq.trans_le size)

private theorem ratio {x : ℕ} (h : 2^(16*units n) * x ≤ Y n) :
    (x : ℝ) / Y n ≤ (2:ℝ)^(-16*(units n : ℝ)) := by
  have pos : (0:ℝ) < Y n := by exact_mod_cast Y_pos n
  rw [show -16*(units n : ℝ) = -((16*units n : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num),Real.rpow_natCast,← one_div]
  apply (div_le_div_iff₀ pos (by positivity)).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast h

private theorem lower {P : Tape n → Prop} {S : ℕ} (hn : 2*step+1 ≤ n)
    (b : S ≤ 2^(4*units n) → 2^(16*units n) * Nat.card {x // f n x ∧ P x} ≤ Y n)
    (each : ∀ x, f n x → P x) :
    2^(n/step) ≤ 2^(4*units n) ∧ 2^(4*units n) < S := by
  obtain ⟨u,p,hu,hp,e,r⟩ := choose_size hn
  have eq := (quotient hp e).1
  refine ⟨Nat.pow_le_pow_right (by decide) (by rwa [eq]),Nat.lt_of_not_ge fun small => ?_⟩
  have c : Nat.card {x // f n x ∧ P x} = Y n := Nat.card_congr <|
    Equiv.subtypeEquivRight (fun x => and_iff_left_of_imp (each x))
  have a := b small
  rw [c] at a
  have z : 2^1 ≤ 2^(16*units n) := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.le_trans (Nat.mul_le_mul_right _ z) a
  have := Y_pos n
  omega

/-- Theorem 3, including the stronger strict bound S > 2^(4u). -/
theorem theorem3 (hn : 2*step+1 ≤ n) (G : Graph (Fin n) Q) (rel : Reliable G (f n)) :
    0 < Y n ∧
    (Nat.card Q ≤ 2^(4*units n) → (X G : ℝ) / Y n ≤ (2:ℝ)^(-16*(units n : ℝ))) ∧
    ((∀ x, f n x → Once (width (units n)) G x) →
      2^(n/step) < Nat.card Q ∧ 2^(4*units n) < Nat.card Q) := by
  refine ⟨Y_pos n,fun h => ratio (exponential hn G rel h),fun each => ?_⟩
  obtain ⟨a,b⟩ := lower hn (exponential hn G rel) each
  exact ⟨a.trans_lt b,b⟩

/-- The universal consistent-path condition in §1 implies the existential
witness condition in Theorem 3, without increasing the number of vertices. -/
theorem weakly_read_once_lower (hn : 2*step+1 ≤ n) (G : Graph (Fin n) Q)
    (computes : Computes G (f n)) (weak : WeaklyReadOnce G) :
    2^(n/step) < Nat.card Q := by
  obtain ⟨rel,each⟩ := computes_iff.mp computes
  exact ((theorem3 hn G rel).2.2 fun x h =>
    from_noRepeat (noRepeat_of_weaklyReadOnce weak (each x h))).1

def Fraction (G : Graph (Fin n) Q) (κ : ℝ) (x : Tape n) :=
  ∃ t, Reads G x G.start t G.finish ∧
    (rereads (width (units n)) t : ℝ) ≤ κ * width (units n)

def Xκ (G : Graph (Fin n) Q) (κ : ℝ) :=
  Nat.card {x : Tape n // f n x ∧ Fraction G κ x}

omit [Finite Q] in
theorem fraction_iff (G : Graph (Fin n) Q) (pos : 0 ≤ κ) (x : Tape n) :
    Fraction G κ x ↔ Budget (width (units n)) G ⌊κ * width (units n)⌋₊ x := by
  simp only [Fraction,Budget,Nat.le_floor_iff (mul_nonneg pos (Nat.cast_nonneg _))]

omit [Finite Q] in
theorem Xκ_eq (G : Graph (Fin n) Q) (pos : 0 ≤ κ) :
    Xκ G κ = Xk G ⌊κ * width (units n)⌋₊ :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x => and_congr_right' (fraction_iff G pos x))

theorem fraction_bound (hn : 2*step+1 ≤ n) (G : Graph (Fin n) Q)
    (rel : Reliable G (f n)) (pos : 0 < κ) (one : κ ≤ 1)
    (entropy : H₂ κ + κ < 1 / (8 * (block : ℝ))) (size : Nat.card Q ≤ 2^(4*units n)) :
    2^(16*units n) * Xκ G κ ≤ Y n := by
  rw [Xκ_eq G pos.le]
  exact reread_exponential hn G rel size pos one entropy
    (Nat.floor_le (mul_nonneg pos.le (Nat.cast_nonneg _)))

/-- Corollary 17. Both estimates hold from u = 2 by the finite caching argument.
The domain of the binary entropy parameter is explicitly restricted to [0,1]. -/
theorem corollary17 (hn : 2*step+1 ≤ n) (G : Graph (Fin n) Q)
    (rel : Reliable G (f n)) (pos : 0 < κ) (one : κ ≤ 1)
    (entropy : H₂ κ + κ < 1 / (8 * (block : ℝ))) :
    0 < Y n ∧
    (Nat.card Q ≤ 2^(4*units n) →
      (Xκ G κ : ℝ) / Y n ≤ (2:ℝ) ^ (1 - 60 * (units n : ℝ)) +
        (2:ℝ) ^ (6 + block - (24 - 64*κ) * (units n : ℝ)) ∧
      (Xκ G κ : ℝ) / Y n ≤ (2:ℝ)^(-16*(units n : ℝ))) ∧
    ((∀ x, f n x → Fraction G κ x) →
      2^(n/step) < Nat.card Q ∧ 2^(4*units n) < Nat.card Q) := by
  have b := fraction_bound hn G rel pos one entropy
  refine ⟨Y_pos n,fun size => ⟨?_,ratio (b size)⟩,fun each => ?_⟩
  · rw [Xκ_eq G pos.le]
    exact reread_display hn G rel size pos one entropy
      (Nat.floor_le (mul_nonneg pos.le (Nat.cast_nonneg _)))
  · obtain ⟨r,h⟩ := lower hn b each
    exact ⟨r.trans_lt h,h⟩

end
end FirstBatch.I.Flat

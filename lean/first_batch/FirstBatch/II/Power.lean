import FirstBatch.II.Pattern

/-!
# Rational exponents, §4

We prove the bounds without rounding real powers during the induction.
The R estimate uses comparison of cross products before addition, so that
no concavity or differentiability theorem is needed.
-/

namespace FirstBatch.II

namespace Blocks
variable {I : Type}

theorem least_witness (t : Blocks I) (f : I → Nat) :
    ∃ i, f i = t.least f := by
  induction t with
  | last i => exact ⟨i,rfl⟩
  | cons i t ih =>
    obtain ⟨j,h⟩ := ih
    unfold least
    rcases Nat.le_total (f i) (t.least f) with a | a
    · exact ⟨i,(Nat.min_eq_left a).symm⟩
    · exact ⟨j,h.trans (Nat.min_eq_right a).symm⟩

theorem size_le (t : Blocks I) (n : I → Nat) :
    (t.sum (fun _ => 1)) * t.least n ≤ t.sum n := by
  induction t with
  | last i => simp [sum,least]
  | cons i t ih =>
    simp only [sum,least,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.min_le_left _ _)
      ((Nat.mul_le_mul_left _ (Nat.min_le_right _ _)).trans ih)

theorem least_power {c n : I → Nat} {u v : Nat}
    (h : ∀ i, c i ^ v ≤ n i ^ u) (t : Blocks I) :
    t.least c ^ v ≤ t.least n ^ u := by
  induction t with
  | last i => exact h i
  | cons i t ih =>
    simp only [least]
    rcases Nat.le_total (n i) (t.least n) with a | a
    · rw [Nat.min_eq_left a]
      exact (Nat.pow_le_pow_left (Nat.min_le_left _ _) _).trans (h i)
    · rw [Nat.min_eq_right a]
      exact (Nat.pow_le_pow_left (Nat.min_le_right _ _) _).trans ih

theorem left_bound {c n : I → Nat} {u v k : Nat} (h : ∀ i, c i ^ v ≤ n i ^ u)
    (t : Blocks I) (h1 : k ≤ t.sum (fun _ => 1)) (h2 : k ≤ t.least c) :
    k ^ (u+v) ≤ t.sum n ^ u := by
  rw [Nat.pow_add]
  have a := (Nat.pow_le_pow_left h2 v).trans (least_power h t)
  have e := Nat.mul_le_mul (Nat.pow_le_pow_left h1 u) a
  rw [← Nat.mul_pow] at e
  exact e.trans (Nat.pow_le_pow_left (size_le t n) _)

private theorem add_aux {a b c d m v : Nat} (hd : 0 < d)
    (h : a * d ≤ b * c) (e : c ^ v * m ≤ d ^ v) :
    (a+c) ^ v * m ≤ (b+d) ^ v := by
  have hmul : (a+c) * d ≤ (b+d) * c := by
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm d c]
    exact Nat.add_le_add_right h _
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := v) hd)
  rw [Nat.mul_right_comm, ← Nat.mul_pow]
  have g := Nat.mul_le_mul_right m (Nat.pow_le_pow_left hmul v)
  rw [Nat.mul_pow (b+d),Nat.mul_assoc] at g
  exact g.trans (Nat.mul_le_mul_left _ e)

private theorem add_power {a b c d m v : Nat} (hb : 0 < b) (hd : 0 < d)
    (f : a ^ v * m ≤ b ^ v) (e : c ^ v * m ≤ d ^ v) :
    (a+c) ^ v * m ≤ (b+d) ^ v := by
  rcases Nat.le_total (a*d) (b*c) with h | h
  · exact add_aux hd h e
  · rw [Nat.add_comm a c,Nat.add_comm b d]
    rw [Nat.mul_comm b c,Nat.mul_comm a d] at h
    exact add_aux hb h f

theorem sum_power {c n : I → Nat} {u v k : Nat} (huv : u ≤ v)
    (h : ∀ i, c i ^ v ≤ n i ^ u) (pos : ∀ i, 0 < n i)
    (t : Blocks I) (h2 : k ≤ t.least n) :
    t.sum c ^ v * k ^ (v-u) ≤ t.sum n ^ v := by
  have single : ∀ i, k ≤ n i → c i ^ v * k ^ (v-u) ≤ n i ^ v := by
    intro i hi
    have e := Nat.mul_le_mul (h i) (Nat.pow_le_pow_left hi (v-u))
    rw [← Nat.pow_add,Nat.add_sub_of_le huv] at e
    exact e
  induction t with
  | last i => exact single i h2
  | cons i t ih =>
    obtain ⟨a,b⟩ := Nat.le_min.mp h2
    exact add_power (pos i) (sum_pos pos t) (single i a) (ih b)

theorem right_bound {c n : I → Nat} {u v k : Nat} (huv : u ≤ v)
    (h : ∀ i, c i ^ v ≤ n i ^ u) (pos : ∀ i, 0 < n i) (t : Blocks I)
    (h1 : k ≤ t.sum c) (h2 : k ≤ t.least n) :
    k ^ (2*v-u) ≤ t.sum n ^ v := by
  rw [show 2*v-u = v+(v-u) by omega,Nat.pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 v)).trans
    (sum_power huv h pos t h2)

end Blocks

/-- Integer form of (5), including the actual realizing shapes. -/
structure Pair (A : Pattern) (u v : Nat) : Prop where
  positive : 0 < u
  ordered : u ≤ v
  upper : ∀ i, A.value i ^ v ≤ A.width i ^ u
  exactPower : ∀ r : Nat, 0 < r → ∃ i, A.width i = r ^ v ∧ A.value i = r ^ u

namespace Pair
variable {u v : Nat} {A : Pattern}

theorem base (h : 0 < u) : Pair Pattern.basePattern u u := by
  refine ⟨h,Nat.le_refl _,fun _ => Nat.le_refl _,?_⟩
  intro r hr
  have e : r^u - 1 + 1 = r^u := by have : 0 < r^u := Nat.pow_pos hr; omega
  exact ⟨r^u-1,e,e⟩

theorem left (h : Pair A u v) : Pair A.L u (u + v) := by
  refine ⟨h.positive,Nat.le_add_right _ _,?_,?_⟩
  · intro t
    rw [A.L_len, A.L_value]
    exact Blocks.left_bound h.upper t (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  · intro r hr
    obtain ⟨i,hi,hc⟩ := h.exactPower r hr
    have hu : r ^ u - 1 + 1 = r ^ u := by have : 0 < r^u := Nat.pow_pos hr; omega
    refine ⟨Blocks.many i (r^u - 1), ?_, ?_⟩
    · rw [A.L_len,Blocks.sum_many,hu,hi,Nat.pow_add]
    · rw [A.L_value,Blocks.sum_many,Blocks.least_many,hu,hc,Nat.mul_one,Nat.min_self]

theorem right (h : Pair A u v) : Pair A.R v (2*v-u) := by
  have hu := h.positive
  have hv := h.ordered
  refine ⟨by omega,by omega,?_,?_⟩
  · intro t
    rw [A.R_len,A.R_value]
    exact Blocks.right_bound hv h.upper (fun i => (A.F i).pos) t
      (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  · intro r hr
    obtain ⟨i,hi,hc⟩ := h.exactPower r hr
    have he : r^(v-u) - 1 + 1 = r^(v-u) := by
      have : 0 < r^(v-u) := Nat.pow_pos hr
      omega
    refine ⟨Blocks.many i (r^(v-u) - 1), ?_, ?_⟩
    · rw [A.R_len,Blocks.sum_many,he,hi,← Nat.pow_add,show v-u+v = 2*v-u by omega]
    · rw [A.R_value,Blocks.sum_many,Blocks.least_many,he,hc,hi,← Nat.pow_add,
        Nat.sub_add_cancel hv,Nat.min_self]

theorem k_upper (h : Pair A u v) {n : Nat} (hn : 0 < n) :
    A.k n ^ v ≤ n ^ u := by
  obtain ⟨i,hi,hc⟩ := (A.maximum hn).2
  change A.width i = n at hi
  change A.value i = _ at hc
  have e := h.upper i
  rwa [hi,hc] at e

theorem at_power (h : Pair A u v) {r : Nat} (hr : 0 < r) :
    A.k (r ^ v) = r ^ u := by
  have hv : v ≠ 0 := by have := h.ordered; have := h.positive; omega
  obtain ⟨i,hi,hc⟩ := h.exactPower r hr
  have e := h.k_upper (n := r^v) (Nat.pow_pos hr)
  rw [← Nat.pow_mul,Nat.mul_comm v u,Nat.pow_mul] at e
  apply Nat.le_antisymm
  · exact (Nat.pow_le_pow_iff_left hv).mp e
  · rw [← hc,← hi]
    exact A.value_le i

theorem lower (h : Pair A u v) {n r : Nat} (hr : 0 < r) (hsize : r^v ≤ n) :
    r^u ≤ A.k n := by
  rw [← h.at_power hr]
  exact A.k_mono hsize

end Pair

/-- Inverse steps of (6). The proof even allows unreduced exponents. -/
theorem expression_exists (p q : Nat) (hp : 0 < p) (hq : p ≤ q) :
    ∃ a : Expr, Pair a.compile p q := by
  induction q using Nat.strongRecOn generalizing p with
  | ind q ih =>
    by_cases h : p = q
    · subst q
      exact ⟨.B,Pair.base hp⟩
    by_cases h2 : 2*p ≤ q
    · obtain ⟨a,g⟩ := ih (q-p) (by omega) p hp (by omega)
      exact ⟨.L a, by simpa only [Nat.add_sub_of_le hq] using g.left⟩
    · obtain ⟨a,g⟩ := ih p (by omega) (2*p-q) (by omega) (by omega)
      have e : 2*p - (2*p-q) = q := by omega
      exact ⟨.R a, by simpa only [e] using g.right⟩

end FirstBatch.II

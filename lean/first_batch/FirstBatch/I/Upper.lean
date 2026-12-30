import FirstBatch.I.Finite
import FirstBatch.I.Rereads

namespace FirstBatch.I
open Phase6B Phase6B.Semantic Phase6B.Boolean Phase6B.Ports Phase6B.Explicit Phase6B.Shift
open Phase6B.Windows Phase6B.Seeds Phase6B.Segments Phase6B.Eight Phase6B.Frequency
open Phase7B Phase7B.Uniform Phase7B.Verifier FirstBatch.Circuits
noncomputable section

/-- Paper I takes parity on the short initial segment. Paper VI sets H to
false up to the (larger) length den. Both use the same port numbering. -/
def f : Language := fun n x =>
  if 2*step+1 ≤ n then target (asPorts (units n) (extra n) x)
  else parity (List.finRange n) x = false

theorem short {n} (h : n < 2*step+1) (x : Tape n) :
    f n x ↔ parity (List.finRange n) x = false := by rw [f,if_neg (by omega)]

theorem large {n} (h : 2*step+1 ≤ n) (x : Tape n) :
    f n x ↔ target (asPorts (units n) (extra n) x) := by rw [f,if_pos h]

theorem coincide {n} (h : den ≤ n) (x : Tape n) :
    hard n x ↔ f n x := by
  have h' : 2*step+1 ≤ n := by unfold den at h; have := step_pos; omega
  rw [large h',hard,and_iff_right h]

theorem parallel_series (j r : Nat) (t : Term) : Parallel (series r j t) := by
  induction r generalizing j t with
  | zero => exact .const _
  | succ r ih =>
    rw [series]
    exact .pair _ (.pair _ (.cmp ..) (.wire _))
      (.xor _ (.pair _ (.wire _) (ih _ _)))

theorem parallel_check : Parallel Verifier.check :=
  .pair _ (.cmp ..)
    (.pair _ (.all _ (.pair _ (parallel_series ..) (.const _)))
      (.pair _ (.xor _ (.wire _)) (.pair _ (.wire _)
        (.pair _ (.xor _ (.wire _)) (.xor _ (.xor _ (.wire _)))))))

theorem hard_ac : UniformAC hard :=
  (by_test parallel_check (f:=hard) (fun _ x => check_ok x _ rfl)).2

/-- Proposition 4, both memberships for I's exact choice at *all* lengths. -/
theorem proposition4 : L f ∧ UniformAC f := by
  apply test_patch parallel_check den
  intro n big x
  exact (check_ok x _ rfl).trans (coincide big x)

theorem circuit_bounds :
    ∃ (d : Nat) (C : Nat → Tree), (∀ n, (C n).within d n) ∧
      Poly (fun n => (C n).gates) ∧ (∀ n x, (C n).eval x = true ↔ f n x) :=
  realize proposition4.2

theorem exact_layout {n : Nat} (h : 2*step+1 ≤ n) :
    2 ≤ units n ∧ extra n < step ∧ lengthN (units n) (extra n) = n := by
  obtain ⟨u,p,hu,hp,e,_⟩ := choose_size h
  obtain ⟨a,b⟩ := quotient hp e
  rw [a,b]
  exact ⟨hu,hp,e⟩

/-- Port form of Theorem 3. The semantic lower bound uses only the
read-once-on-data witness, not global read-once. -/
theorem theorem3 {u p : Nat} (hu : 2 ≤ u) (hp : p < step)
    {Q : Type} (G : Graph (Inputs u p) Q) (rel : Reliable G target)
    (qs : List Q) (pool : ∀ q, q ∈ qs) :
    ((domain u p).Nodup ∧ 0 < (domain u p).length ∧
       ∀ w, w ∈ domain u p ↔ target w) ∧
    (qs.length ≤ 2^(4*u) →
      2^(16*u)*(select (domain u p) (OnceData G)).length ≤ (domain u p).length) ∧
    ((∀ w, target w → OnceData G w) → 2^(lengthN u p / step) < qs.length) := by
  refine ⟨⟨positive_nd ..,inhabited u p,positive_iff⟩,exponential hu G rel qs pool,?_⟩
  intro each
  apply reread_lower (k:=0) hu hp G rel qs pool (Nat.zero_le _)
  · rw [Volume.vol_zero,Nat.pow_zero,Nat.one_mul]
    exact Nat.two_pow_pos _
  · exact fun w hw => (data_zero _ _).mpr (each w hw)

#print axioms theorem3
#print axioms proposition4
#print axioms circuit_bounds
end
end FirstBatch.I

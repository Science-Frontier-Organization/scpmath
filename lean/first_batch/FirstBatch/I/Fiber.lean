import FirstBatch.I.Entropy

/-! Lemma 6 in the full range of parameters, including more coefficient
rows than specified points and the empty set of interpolation conditions.
The uniform law here is the normalized counting measure on seeds. -/

namespace FirstBatch.I
open Phase6B.Shift Phase6B.Seeds Phase6B.Semantic Phase6B.Windows Phase6B.Boolean
open Classical
noncomputable section
variable {m d D l : ℕ}

def blanks (n : ℕ) : List Seq := List.ofFn (fun _ : Fin n => nilS)

lemma horner_pad (x : Bits m) (u : List Seq) (n : ℕ) :
    horner x (u ++ blanks n) = horner x u := by
  induction u with
  | nil => exact blank_horner n x
  | cons c u ih => rw [List.cons_append,horner,ih,horner]

theorem interpolate_many (xs : List (Bits m)) (nd : xs.Nodup) (le : xs.length ≤ D)
    (v : Bits m → Bits l) : ∃ a : Seed m D l, ∀ x ∈ xs, sample a x = v x := by
  obtain ⟨w,e,h⟩ := interpolate xs nd (fun x => pad (v x))
  let u := w ++ blanks (D-xs.length)
  have ue : u.length = D := by
    simp only [u,List.length_append,e,blanks,List.length_ofFn]
    omega
  let a : Seed m D l := fun i => cut (l+D*m) (u[i.val]'(by rw [ue]; exact i.isLt))
  have eq : table a = u.map (fun b => pad (cut (l+D*m) b)) := by
    apply List.ext_getElem
    · simp [table,ue]
    · intro i _ _
      simp [table,a]
  refine ⟨a,?_⟩
  intro x hx
  funext i
  unfold sample cut
  rw [eq,finite_part]
  · unfold u
    rw [horner_pad,h x hx]
    exact congrFun (cut_pad (v x)) i
  · rw [ue]
    exact Nat.add_lt_add_right i.isLt _

def joint {xs : List (Bits m)} (len : xs.length = d) (a : Seed m D l) : Fin d → Bits l :=
  fun i => sample a (xs[i.val]'(by rw [len]; exact i.isLt))

theorem equal_fibers {xs : List (Bits m)} (nd : xs.Nodup) (len : xs.length = d)
    (le : d ≤ D) (v : Fin d → Bits l) :
    (select (seeds m D l) (fun a => joint len a = v)).length =
    (select (seeds m D l) (zeroAt xs)).length := by
  obtain ⟨w,hw⟩ := assign_get nd len v (zeroBits _)
  obtain ⟨a,ha⟩ := interpolate_many xs nd (len.le.trans le) w
  have eq : (fun a : Seed m D l => joint len a = v) =
      (fun a => ∀ x ∈ xs, sample a x = w x) := by
    funext b
    apply propext
    constructor
    · intro e x hx
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
      let i := Fin.cast len j
      exact (congrFun e i).trans (hw i).symm
    · intro e
      funext i
      exact (e _ (List.getElem_mem _)).trans (hw i)
  rw [eq]
  exact translate w a ha

theorem all_zero_many {xs : List (Bits m)} (nd : xs.Nodup) (len : xs.length = d)
    (le : d ≤ D) (l : ℕ) :
    2^(l*d) * (select (seeds m D l) (zeroAt xs)).length = (seeds m D l).length := by
  have e := count_fibers (seeds m D l) (tuples (allBits l) d) (joint len) _
    (seed_nd ..) (tuples_nd (bit_nd _) _) (fun v => tuples_mem bit_mem v)
    (equal_fibers nd len le)
  rwa [tuples_length,bit_len,←Nat.pow_mul] at e

theorem lemma6 {xs : List (Bits m)} (nd : xs.Nodup) (len : xs.length = d)
    (le : d ≤ D) (l : ℕ) :
    (∀ v : Bits m → Bits l, ∃ a : Seed m d l, ∀ x ∈ xs, sample a x = v x) ∧
    (∀ v : Fin d → Bits l,
      ((select (seeds m D l) (fun a => joint len a = v)).length : ℝ) /
        (seeds m D l).length = ((2:ℝ)^(l*d))⁻¹) ∧
    ((select (seeds m D l) (zeroAt xs)).length:ℝ) / (seeds m D l).length =
      ((2:ℝ)^(l*d))⁻¹ := by
  have a : ((select (seeds m D l) (zeroAt xs)).length:ℝ) / (seeds m D l).length =
      ((2:ℝ)^(l*d))⁻¹ := by
    have z : (0:ℝ) < (seeds m D l).length := by rw [seed_len]; positivity
    rw [←one_div,div_eq_div_iff z.ne' (by positivity),one_mul,mul_comm]
    exact_mod_cast all_zero_many nd len le l
  exact ⟨finite_interpolation xs nd len,fun v => by rw [equal_fibers nd len le v]; exact a,a⟩

/-- Exact integer comparisons for the scales in (1) and (5). -/
theorem scales :
    Phase6B.Volume.block = 2^88 - 2^45 ∧ side = 2^100 ∧ degreeN = 2^200 ∧
    10^148 ≤ step ∧ step < 10^149 ∧
    10^149 ≤ 2*step+1 ∧ 2*step+1 < 10^150 ∧
    64*Phase6B.Volume.block + 128*Phase6B.Volume.block*side + 64 < 2^195 ∧
    128*(2^195) = 4*degreeN := by decide +kernel

#print axioms lemma6
#print axioms scales
end
end FirstBatch.I

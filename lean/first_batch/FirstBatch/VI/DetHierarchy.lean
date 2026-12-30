import FirstBatch.VI.DetSaturation
import FirstBatch.VI.Scales

/-!
# VI, Remark 6.9(3)–(4)

The initial lower bounds hold against the larger nondeterministic model.
The upper witnesses are proved in the deterministic class with the same
program realizing the language and the budget. The outer-floor scale is
handled by strict intermediate multipliers and eventual inequalities.
-/

namespace FirstBatch.VI.D
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.Rates Phase6B.Boolean
open Filter Topology
noncomputable section

variable {a b θ : ℝ} {h K U : ℕ → ℕ} {p q : ℕ}

theorem star_linear : Star id = L := by
  funext f
  apply propext
  constructor
  · rintro ⟨_,_,u⟩
    exact in_L u
  · intro l
    have e : rate id 1 = id := by funext n; simp [rate]
    refine ⟨1,zero_lt_one,?_⟩
    rwa [R,e,D.full]

theorem corollary53 (ha : 0 ≤ a) (ab : a < b) :
    R id a = R id b ↔ R id a = L := by
  obtain ⟨_,_,p,_⟩ := linear_pair ha ab
  simpa only [star_linear] using (theorem52 p ha ab).1

/-- Also covers the enlarged interval from Appendix B. -/
theorem theorem62_wide (ha : 0 ≤ a) (ab : a < b)
    (bound : a ≤ 1/((7*step : ℕ):ℝ)) : Strict id a b := by
  obtain ⟨_,_,p,_⟩ := linear_pair ha ab
  refine from_hardness ha ab p (of_uniform I.hard_ac) (by rw [star_linear]; exact Verifier.in_L) ?_
  intro g
  have v := rate_mono bound _ g
  rw [R,reciprocal] at v
  exact appendixB (subset v)

theorem theorem62 (ha : 0 ≤ a) (ab : a < b) (bound : a ≤ 1/(den:ℝ)) :
    Strict id a b := by
  apply theorem62_wide ha ab
  refine bound.trans (one_div_le_one_div_of_le ?_ ?_)
  · exact_mod_cast Nat.mul_pos (by decide : 0<7) Phase6B.Ports.step_pos
  · exact_mod_cast (show 7*step ≤ den by unfold den; omega)

/-- The explicit witness at zero, with a deterministic upper budget and
a lower bound against the union of all nondeterministic sublinear classes. -/
theorem explicit_zero {c : ℕ} (hc : 0 < c) (h : 1/(c:ℝ) ≤ b) :
    L (pad c) ∧ AC (pad c) ∧ R id b (pad c) ∧ ¬sublinearClass (pad c) := by
  have t : LogMap (fun n => n/c) := term_length (len.div (Num.k _))
  have det : D id hard := by rw [D.full]; exact Verifier.in_L
  have u := simulate t det
  refine ⟨in_L u,ac_prefix t (fun n => Nat.div_le_self ..) (of_uniform I.hard_ac),
    rate_mono h _ ?_,?_⟩
  · rw [R,reciprocal]
    exact u
  · exact fun ⟨_,k,m⟩ => pad_lower hc k m

theorem cut_upper (hlog : LogMap h) (m : ℕ) :
    L (changed (cutLength h m) hard) ∧ AC (changed (cutLength h m) hard) ∧
      R h m (changed (cutLength h m) hard) := by
  have c := VI.cut_ok hlog m
  have u := simulate c (show D id hard by rw [D.full]; exact Verifier.in_L)
  refine ⟨in_L u,ac_prefix c (fun _ => min_le_left ..) (of_uniform I.hard_ac),mono ?_ _ u⟩
  intro n
  change cutLength h m n ≤ rate h m n
  rw [rate,← Nat.cast_mul,Nat.floor_natCast]
  exact min_le_right ..

theorem theorem65 (hlog : LogMap h) (g : Grows h)
    (ha : 0 ≤ a) (ab : a < b) (p : Pair h a b K U) : Strict h a b := by
  obtain ⟨m,hm⟩ := exists_nat_gt (a * (den : ℝ))
  obtain ⟨_,c,u⟩ := cut_upper hlog m
  exact from_hardness ha ab p c (to_star u) (fun h => cut_lower ha hm g (subset h))

theorem corollary68 (hp : 2 ≤ p) (ha : 0 ≤ a) (ab : a < b) :
    Strict (polylog p) a b := by
  obtain ⟨_,_,pair⟩ := polylog_pair ha ab (show 0 < p by omega)
  exact theorem65 (polylog_log p) (polylog_grows hp) ha ab pair

theorem outer_to_inner (ht : 0 < θ) (ha : 0 ≤ a) (ab : a < b) :
    Phase7B.Sub (D (outerRate θ a)) (R (power θ) b) := by
  have hb := ha.trans_lt ab
  have ev := (tendsto_order.mp (power_ratio ht)).1 (a/b) ((div_lt_one hb).mpr ab)
  intro f hf
  refine eventual_rate ?_ hf
  filter_upwards [ev,eventually_gt_atTop (0:ℕ)] with n h hn
  have pos : 0 < (n:ℝ)^θ := by positivity
  have e := (div_lt_div_iff₀ hb pos).mp h
  apply Nat.floor_mono
  exact e.le.trans_eq (mul_comm _ _)

theorem inner_to_outer (θ : ℝ) (ha : 0 ≤ a) (ab : a ≤ b) :
    Phase7B.Sub (R (power θ) a) (D (outerRate θ b)) := by
  apply mono
  intro n
  apply Nat.floor_mono
  exact mul_le_mul ab (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^θ))
    (Nat.cast_nonneg _) (ha.trans ab)

/-- Remark 6.9(4). No elimination of an additive constant is used. -/
theorem corollary67 (hp : 0 < p) (pq : p < q) (ha : 0 ≤ a) (ab : a < b) :
    let θ := (p:ℝ)/q
    Phase7B.Proper (D (outerRate θ a)) (D (outerRate θ b)) ∧
      ∃ f, L f ∧ AC f ∧ D (outerRate θ b) f ∧ ¬ D (outerRate θ a) f := by
  intro θ
  have hq := hp.trans pq
  have ht : 0 < θ := by unfold θ; positivity
  have hs : θ < 1 := (div_lt_one (by positivity : 0<(q:ℝ))).mpr (by exact_mod_cast pq)
  obtain ⟨a',aa',a'b⟩ := exists_between ab
  obtain ⟨b',a'b',b'b⟩ := exists_between a'b
  have hp' := ha.trans aa'.le
  obtain ⟨_,_,pair⟩ := power_pair hp' a'b' ht
  obtain ⟨_,f,l,c,u,v⟩ := theorem65 (lemmaC1 p hq).1 (power_grows ht hs) hp' a'b' pair
  have left := outer_to_inner ht ha aa'
  have right := inner_to_outer θ (hp'.trans a'b'.le) b'b.le
  have hi := right f u
  have lo := mt (left f) v
  exact ⟨⟨fun y hy => right y (rate_mono a'b'.le y (left y hy)),f,hi,lo⟩,f,l,c,hi,lo⟩

#print axioms theorem62_wide
#print axioms theorem65
#print axioms corollary67
#print axioms corollary68
end
end FirstBatch.VI.D

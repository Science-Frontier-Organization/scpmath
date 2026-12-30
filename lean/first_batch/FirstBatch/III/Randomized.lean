import FirstBatch.III.Completion
import FirstBatch.III.Adaptive

/-! # Random assignment and the relation to the complete-path optimum -/

noncomputable section
namespace FirstBatch.III.Adjacent
open Local

variable {n : ℕ}

def first (w : Law (States n)) := w.map (fun s => (paths n s).1)
def second (w : Law (States n)) := w.map (fun s => (paths n s).2)

theorem report_arms (w : Law (States n)) :
    report w = observe (first w) (second w) := by
  simpa only [first,second,Law.map_map] using (to_coupling w).symm

/-- Choosing the pair itself as the response type and taking an independent
assignment preserves the two arm laws, even at zero-mass cells. -/
theorem randomized (w : Law (States n)) (hp : Pure w) (a : Law Bit)
    (ha : ∀ b, 0 < a b) :
    ∃ (joint : Law (Bit × States n)) (f : Fin (n+1) → Bit → States n → Bit),
      (∀ z s, joint (z,s) = a z * w s) ∧
      (∀ s, 0 < w s → ∀ i, f i (prev 0 (paths n s).1 i) s = (s i).1 ∧
        f i (prev 1 (paths n s).2 i) s = (s i).2) ∧
      (∀ x, joint.map (fun z => (z.1,(paths n z.2).1)) (0,x) / a 0 = first w x) ∧
       ∀ y, joint.map (fun z => (z.1,(paths n z.2).2)) (1,y) / a 1 = second w y := by
  obtain ⟨f,hf⟩ := (pure_functions w).mp hp
  have h (g : States n → Word (n+1)) (b : Bit) (x : Word (n+1)) :
      (a.prod w).map (fun z => (z.1,g z.2)) (b,x) / a b = w.map g x := by
    have he : (a.prod w).map (fun z => (z.1,g z.2)) = a.prod (w.map g) := by
      apply Law.ext_mean
      intro v
      simp only [Law.mean_map,Law.mean_prod]
    rw [he]
    exact mul_div_cancel_left₀ _ (ha b).ne'
  exact ⟨a.prod w,f,fun _ _ => rfl,hf,
    h (fun s => (paths n s).1) 0,h (fun s => (paths n s).2) 1⟩

theorem pure_iff_eta (p q : Law (Word (n+1))) :
    (∃ w, first w = p ∧ second w = q ∧ Pure w) ↔ η p q = 0 := by
  constructor
  · rintro ⟨w,rfl,rfl,hp⟩
    have h : Coupling (first w) (second w) (w.map (paths n)) := by
      simp [Coupling,Law.map_map,first,second]
    apply le_antisymm _ (F_nonneg ..)
    refine (transport_le Cost.exception.fare h).trans_eq ?_
    rw [Law.mean_map]
    refine (w.mean_congr (g := fun _ => 0) ?_).trans (Law.mean_const ..)
    intro s hs
    change Cost.exception (count s) = 0
    rw [hp s hs,Cost.at_zero]
  · intro he
    obtain ⟨u,hu,he',_⟩ := optimal Cost.exception.fare p q
    refine ⟨u.map (paths n).symm,?_,?_,?_⟩
    · rw [first,Law.map_map]
      exact hu.1
    · rw [second,Law.map_map]
      exact hu.2
    · intro s hs
      rw [Law.map_equiv] at hs
      by_contra h
      have hl : u (paths n s) * Cost.exception.fare (paths n s) ≤ u.mean Cost.exception.fare :=
        Finset.single_le_sum (f := fun z => u z * Cost.exception.fare z)
          (fun i _ => mul_nonneg (u.nonneg i) (Cost.fare_nonneg ..)) (Finset.mem_univ _)
      have hx : Cost.exception.fare (paths n s) = 1 := if_neg h
      rw [hx,mul_one,he'.trans he] at hl
      exact (not_lt.mpr hl) hs

theorem observe_of_pairs (p q q' : Law (Word (n+1))) (h : pairTable q = pairTable q') :
    observe p q = observe p q' := by
  have hm : meansOf q = meansOf q' := by
    funext i
    have t := congrArg (fun u : Law Pair => u.mean fun z => bitMass z.1)
      (congrFun (congrFun h i) i)
    simpa only [pairTable,Law.mean_map] using t
  have ha : changesOf q = changesOf q' := by
    funext j
    have t := congrArg (fun u : Law Pair => u.mean fun z => bitMass (z.1 + z.2))
      (congrFun (congrFun h j.castSucc) j.succ)
    simpa only [pairTable,Law.mean_map] using t
  rw [observe,observe,hm,ha]

/-- Section 3.2, last sentence. The very same pure pairing is compatible
with the adjacent tables for every point on the least-favorable line. -/
theorem pure_reports (hd : 3 ≤ n+1) :
    ∃ (p : Law (Word (n+1))) (w : Law (States n)), Pure w ∧ first w = p ∧
      ∀ t : Prob, report w = observe p ((parityLaw (n+1) 0).mix (parityLaw (n+1) 1) t) ∧
        ∀ c : Cost, F c p ((parityLaw (n+1) 0).mix (parityLaw (n+1) 1) t) = t.val * Λ (n+1) := by
  obtain ⟨p,hp⟩ := theorem1_family (d := n+1) (by omega)
  have hη : η p (parityLaw (n+1) 0) = 0 := by simpa using hp Cost.exception 0
  obtain ⟨w,h₀,h₁,hw⟩ := (pure_iff_eta ..).mpr hη
  refine ⟨p,w,hw,h₀,fun t => ⟨?_,fun c => hp c t⟩⟩
  rw [report_arms,h₀,h₁]
  apply observe_of_pairs
  apply pair_of_tables hd
  exact shift_table (Shift.from_left _ _ t) (by omega)

end FirstBatch.III.Adjacent

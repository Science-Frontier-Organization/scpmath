import Rescale

/-!
VI, §6.3, step 2. A graph restriction, not an inverse simulation:
only the suffix is frozen, so the number of states is unchanged even
when the original length is superpolynomial in the prefix length.
-/
namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Segments Phase6B.Eight
open Phase6B.Boolean Phase6B.Semantic
noncomputable section
variable {n m : Nat} {Q : Type} {G : Graph (Fin n) Q} {a b : Q} {w : Tape m}

def frozen (hm : m ≤ n) (G : Graph (Fin n) Q) : Graph (Fin m) Q where
  start := G.start
  finish := G.finish
  free := fun p q => G.free p q ∨ ∃ i, m ≤ i.val ∧ G.edge p i false q
  edge := fun p i x q => G.edge p (i.castLE hm) x q

theorem project (hm : m ≤ n) {t}
    (r : Reads G (window n w) a t b) : Reads (frozen hm G) w a (retape m t) b := by
  induction r with
  | stop => exact .stop _
  | free z _ ih => exact .free (.inl z) ih
  | @test p q a t i h _ ih =>
    have e : retape m (i::t) = ask m i.val ++ retape m t := by simp [retape]
    rw [e,ask]
    by_cases hi : i.val < m
    · rw [dif_pos hi,List.singleton_append]
      simp only [window,bits,dif_pos hi] at h
      exact .test (i:=⟨i.val,hi⟩) h ih
    · rw [dif_neg hi,List.nil_append]
      simp only [window,bits,dif_neg hi] at h
      exact .free (.inr ⟨i,Nat.le_of_not_lt hi,h⟩) ih

theorem lift (hm : m ≤ n) {t} (r : Reads (frozen hm G) w a t b) :
    ∃ z, Reads G (window n w) a z b := by
  induction r with
  | stop => exact ⟨[],.stop _⟩
  | @free p q a t h _ ih =>
    obtain ⟨z,hz⟩ := ih
    rcases h with e | ⟨i,hi,e⟩
    · exact ⟨_,.free e hz⟩
    · have eq : window n w i = false := by simp [window,bits,Nat.not_lt.mpr hi]
      exact ⟨_,.test (i:=i) (by rw [eq];exact e) hz⟩
  | @test p q a t i h _ ih =>
    obtain ⟨z,hz⟩ := ih
    have eq : window n w (i.castLE hm) = w i := by simp [window,bits,i.isLt]
    exact ⟨_,.test (i:=i.castLE hm) (by rw [eq];exact h) hz⟩

theorem frozen_correct (hm : m ≤ n) (F : Tape m → Prop)
    (rel : Reliable G (fun x => F (window m x))) : Reliable (frozen hm G) F := by
  rw [reliable_iff] at *
  intro w t r
  obtain ⟨z,hz⟩ := lift hm r
  have h := rel (window n w) z hz
  simpa only [window_of_le _ hm] using h

theorem frozen_cheap (hm : m ≤ n) (F : Tape m → Prop) {k}
    (all : ∀ x, F (window m x) → Cheap G k x) (w : Tape m) (h : F w) :
    Cheap (frozen hm G) k w := by
  obtain ⟨t,r,b⟩ := all (window n w) (by rwa [window_of_le _ hm])
  exact ⟨_,project hm r,Nat.le_trans (retape_cost m t) b⟩

theorem prefix_lower {K k : Nat → Nat}
    (probes : ∀ d : Nat, ∃ n, K n ≤ n ∧ den ≤ K n ∧ k n ≤ quota (K n) ∧
      (n+2)^d + quota (K n) ≤ 2^(K n / step)) :
    ¬ SmallWitness (changed K hard) k := by
  rintro ⟨g,⟨d,hg⟩,graphs⟩
  obtain ⟨n,hm,big,cheap,h⟩ := probes d
  obtain ⟨Q,G,qs,pool,cap,rel,all⟩ := graphs n
  have onPrefix := frozen_correct hm (hard (K n)) rel
  have low := binary_lower big (frozen hm G) onPrefix qs pool (by
    intro w hw
    obtain ⟨t,r,b⟩ := frozen_cheap hm (hard (K n)) all w hw
    exact ⟨t,r,Nat.le_trans b cheap⟩)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans cap (hg n)) _) h) low

#print axioms prefix_lower
end
end FirstBatch.VI

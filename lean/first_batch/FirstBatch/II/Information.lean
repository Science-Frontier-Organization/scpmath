import FirstBatch.II.InformationFinite
import FirstBatch.II.InformationReceiver
import FirstBatch.II.Shapes

/-!
# Paper II, page 5: the conditional entropy proof of the lower bound

These interfaces are independent of the likelihood estimate. A local
reduction fixes k queries legal on the whole embedded cube. The channel
for that cube has a single encoder for all j and uses the original public
and private tape laws at their original message length.
-/

namespace FirstBatch.II
open Information MeasureTheory
noncomputable section

variable {k n b : ℕ} {ε : ℝ} {coins : Coins}
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X Y : Type} {F : Task X Y}

/-- A length-b protocol on the original tapes gives all the conditional
entropy inequalities for the channel induced by its own encoder. -/
theorem TapeOn.information (h : TapeOn P Q coins ε (indexTask k) b) (he : ε < 1/2) :
    ∃ (A : S → T → Bits k → Bits b) (D : S → Bits b → Bits k) (ha : Visible A),
      (∀ m j, Observable (fun s => D s m j)) ∧
      (coins = .priv → ∀ s t v z, A s v z = A t v z) ∧
      (∀ z j, (∫ w : S × T, err (D w.1 (A w.1 w.2 z) j) (z j) ∂P.prod Q) ≤ ε) ∧
      Bounds P (channel Q A ha) ε := by
  obtain ⟨A,D,ha,hd,hp,g⟩ := h
  have hh := fun z j => g z j (z j) rfl
  exact ⟨A,D,ha,hd,hp,hh,original_information ha hd he hh⟩

theorem TapeOn.information_lower (h : TapeOn P Q coins ε (indexTask k) b) (he : ε < 1/2) :
    (1 - h₂ ε) * k ≤ (b:ℝ) := by
  obtain ⟨_,_,_,_,_,_,hb⟩ := h.information he
  exact hb.lower

theorem Taped.information_lower (h : Taped coins ε (indexTask k) b) (he : ε < 1/2) :
    (1 - h₂ ε) * k ≤ (b:ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,_,ht⟩ := h
  exact ht.information_lower he

/-- Direct specialization to the stochastic encoder of `Random`, without
changing even the law of its finite seed. -/
theorem Random.information_lower (h : Random coins ε (indexTask k) b) (he : ε < 1/2) :
    (1 - h₂ ε) * k ≤ (b:ℝ) := by
  obtain ⟨S,_,p,a,d,_,g⟩ := h
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := finite_information p a
    (fun s => deterministic (d s)) he (fun z j => by
      simp only [risk_deterministic]
      exact g z j (z j) rfl)
  exact h₁.trans (h₂.trans h₃)

/-- No decoder choice can alter the channel: it is constructed before the
coordinate is specified. The embedded query is the same for every word. -/
theorem Reduces.information (r : Reduces (indexTask k) F)
    (h : TapeOn P Q coins ε F b) (he : ε < 1/2) :
    ∃ (x : Bits k → X) (y : Fin k → Y)
      (A : S → T → X → Bits b) (D : S → Bits b → Y → Bool)
      (ha : ∀ u, Observable (fun w : S × T => A w.1 w.2 u)),
      (∀ z j, F (x z) (y j) (z j)) ∧
      (∀ m v, Observable (fun s => D s m v)) ∧
      (coins = .priv → ∀ s t w u, A s w u = A t w u) ∧
      (∀ u v o, F u v o →
        (∫ w : S × T, err (D w.1 (A w.1 w.2 u) v) o ∂P.prod Q) ≤ ε) ∧
      Bounds P (channel Q (fun s t z => A s t (x z)) (fun z => ha (x z))) ε := by
  obtain ⟨x,y,hr⟩ := r
  obtain ⟨A,D,ha,hd,hp,g⟩ := h
  have hc := fun z j => hr z j (z j) rfl
  refine ⟨x,y,A,D,ha,hc,hd,hp,g,?_⟩
  exact original_information (D := fun s m j => D s m (y j))
    (fun z => ha (x z)) (fun m j => hd m (y j)) he
    (fun z j => g _ _ _ (hc z j))

theorem Reduces.information_lower (r : Reduces (indexTask k) F)
    (h : TapeOn P Q coins ε F b) (he : ε < 1/2) :
    (1 - h₂ ε) * k ≤ (b:ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hb⟩ := r.information h he
  exact hb.lower

theorem SameCost.information_lower (h : SameCost F (indexTask k))
    (h₀ : 0 ≤ ε) (he : ε < 1/2) (coins : Coins) :
    (1 - h₂ ε) * k ≤ (Rcost coins ε F : ℝ) := by
  rw [h.random_eq coins ε]
  have hr := (index_exact k).random h₀ coins
  exact (minCost.spec ⟨k,hr⟩).information_lower he

/-- Lower side of (2) for every expression and every positive length,
using the original independent-tape definition of communication cost. -/
theorem Expr.entropy_lower (a : Expr) (hn : 0 < n) (h₀ : 0 ≤ ε) (he : ε < 1/2)
    (coins : Coins) :
    (1 - h₂ ε) * a.compile.k n ≤ (tapeCost coins ε (a.compile.task n) : ℝ) := by
  letI := a.finite.1
  letI := a.finite.2
  rw [tapeCost_eq]
  exact (a.graph_index hn).information_lower h₀ he coins

end
end FirstBatch.II

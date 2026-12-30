import FirstBatch.II.Collapse

/-! # Public and private tapes on arbitrary probability spaces

The sharing convention gives Alice and Bob access to S in the public
model. S can include any randomness used solely by Bob. T is an
independent draw for Alice. In the private model her encoder must ignore
S. A table is sampled before either input and may answer any legal query.
-/

namespace FirstBatch.II
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section

variable {X Y O : Type} {coins : Coins} {ε : ℝ} {H : Problem X Y O} {b : ℕ}

def TapeOn {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (P : Measure S) (Q : Measure T) (coins : Coins) (ε : ℝ) (H : Problem X Y O) (b : ℕ) :=
  ∃ (a : S → T → X → Bits b) (d : S → Bits b → Y → O),
    (∀ x, Observable (fun z : S × T => a z.1 z.2 x)) ∧
    (∀ m y, Observable (fun s => d s m y)) ∧
    (coins = .priv → ∀ s t v x, a s v x = a t v x) ∧
    ∀ x y o, H x y o → (∫ z : S × T, err (d z.1 (a z.1 z.2 x) y) o ∂P.prod Q) ≤ ε

def Taped (coins : Coins) (ε : ℝ) (H : Problem X Y O) (b : ℕ) :=
  ∃ (S T : Type) (_ : MeasurableSpace S) (_ : MeasurableSpace T)
    (P : Measure S) (Q : Measure T),
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ TapeOn P Q coins ε H b

def tapeCost (coins : Coins) (ε : ℝ) (H : Problem X Y O) := minCost (Taped coins ε H)

theorem TapeOn.seeded {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [Finite X] [Finite Y] [Finite O] (h : TapeOn P Q coins ε H b) : Seeded coins ε H b := by
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  letI := Fintype.ofFinite O
  obtain ⟨a,d,ha,hd,e,g⟩ := h
  have hb : Observable d := Observable.pi fun m => Observable.pi (hd m)
  cases coins with
  | pub =>
    have ht : Observable (fun z : S × T => (d z.1,a z.1 z.2)) :=
      (hb.comp measurable_fst).pair (Observable.pi ha)
    refine ⟨(Bits b → Y → O) × (X → Bits b),Unit,inferInstance,inferInstance,
      Law.collapse (P.prod Q) ht,Law.pure (),fun u _ => u.2,Prod.fst,
      (fun hc => by cases hc),?_⟩
    intro x y o hx
    simp only [Law.mean_const,Law.collapse_mean]
    exact g x y o hx
  | priv =>
    obtain ⟨s,_⟩ := (ae_of_all P fun _ => trivial).exists
    have ht : Observable (a s) :=
      Observable.pi fun x => (ha x).comp measurable_prodMk_left
    refine ⟨Bits b → Y → O,X → Bits b,inferInstance,inferInstance,
      Law.collapse P hb,Law.collapse Q ht,fun _ u => u,id,fun _ _ _ _ _ => rfl,?_⟩
    intro x y o hx
    have h₁ := Law.collapse_product P Q hb ht
      (fun i j => err (i (j x) y) o)
    refine h₁.trans_le (le_trans (le_of_eq ?_) (g x y o hx))
    exact integral_congr_ae (ae_of_all _ fun z => congrArg (fun m => err (d z.1 m y) o) (e rfl s z.1 z.2 x))

theorem Taped.seeded [Finite X] [Finite Y] [Finite O] (h : Taped coins ε H b) :
    Seeded coins ε H b := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := h
  exact h.seeded

theorem Seeded.taped (h : Seeded coins ε H b) : Taped coins ε H b := by
  obtain ⟨S,T,_,_,μ,ν,a,d,hp,g⟩ := h
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSpace T := ⊤
  letI : MeasurableSingletonClass S := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  letI : MeasurableSingletonClass T := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  refine ⟨S,T,⊤,⊤,μ.discrete,ν.discrete,inferInstance,inferInstance,a,d,
    fun _ => Observable.full _,fun _ _ => Observable.full _,hp,?_⟩
  intro x y o hx
  have he := Law.collapse_product μ.discrete ν.discrete
    (Observable.full id) (Observable.full id) (fun s t => err (d s (a s t x) y) o)
  rw [Law.discrete_collapse,Law.discrete_collapse] at he
  exact he.symm.trans_le (g x y o hx)

/-- Compression and realization preserve the exact message length and
the per-input error threshold, including zero error. -/
theorem random_iff_taped [Finite X] [Finite Y] [Finite O] :
    Random coins ε H b ↔ Taped coins ε H b :=
  ⟨fun h => h.seeded.taped,fun h => h.seeded.random⟩

theorem tapeCost_eq [Finite X] [Finite Y] [Finite O] (coins : Coins) (ε : ℝ)
    (H : Problem X Y O) : tapeCost coins ε H = Rcost coins ε H :=
  congrArg minCost (funext fun _ => propext random_iff_taped.symm)

end
end FirstBatch.II

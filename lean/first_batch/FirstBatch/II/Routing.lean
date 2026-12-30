import FirstBatch.II.Realization

/-! # The exact graph game and the exact minimum cut of a realization -/

namespace FirstBatch.II.Net.Realization
noncomputable section

variable {N : Net} (a : Realization N)

def network : Network where
  V := Pin a.drawing.I
  E := N.Edge
  finiteV := inferInstance
  finiteE := @Fintype.ofFinite _ a.finite
  graph := a.drawing.graph
  s := src
  t := dst
  distinct := terminals
  connected := by
    let p := N.pack ⟨0,N.pos⟩
    exact ⟨a.trace p,a.forward p,a.drawing.simple (a.forward p)⟩

def route (p : N.Path) : a.network.Routes :=
  ⟨a.trace p,a.forward p,a.drawing.simple (a.forward p)⟩

/-- Vertex-simple terminal paths, with their actual directed edge order. -/
def routes : N.Path ≃ a.network.Routes := Equiv.ofBijective a.route (by
  constructor
  · intro p q h
    exact a.distinguish (congrArg Subtype.val h)
  · rintro ⟨l,hl,hs⟩
    obtain ⟨p,h⟩ := a.complete l hl
    exact ⟨p,Subtype.ext h⟩)

lemma routes_incidence (p : N.Path) (e : N.Edge) :
    e ∈ (a.routes p).val ↔ N.Uses p e := (a.incidence p e).symm

lemma routes_mono (p : N.Path) (x : N.Paint) (b : Bool) :
    (∀ e ∈ (a.routes p).val, x e = b) ↔ N.Mono x p b := by
  exact forall_congr' fun e => imp_congr_left (a.routes_incidence p e)

theorem cutValue : a.network.cutValue = N.cap := by
  apply Nat.le_antisymm
  · apply a.network.certified.minimal
    refine ⟨N.cut,?_⟩
    intro q
    obtain ⟨p,rfl⟩ := a.routes.surjective q
    exact ⟨N.pick p,(a.routes_incidence p _).mpr (N.hit p)⟩
  · apply N.minimal
    refine ⟨a.network.certified.cut,?_⟩
    intro p
    exact ⟨a.network.certified.pick (a.routes p),
      (a.routes_incidence p _).mp (a.network.certified.hit (a.routes p))⟩

theorem min_cut : IsLeast {m : ℕ | ∃ C, a.network.IsCut C ∧ C.card = m} N.cap :=
  a.cutValue ▸ a.network.min_cut

variable {I : Type} {F : I → Net} (f : ∀ i, (F i).Realization)

/-- The local reductions leave the edge colouring unchanged, and relabel
Bob's query bijectively even for a family of different shapes. -/
theorem path_queries :
    SameCost (Net.family F) (Network.queries (fun i => (f i).network)) := by
  constructor
  · refine ⟨id,fun p => ⟨p.1,(f p.1).routes p.2⟩,?_⟩
    rintro _ _ b ⟨i,c,p,rfl,rfl,h⟩
    exact ⟨i,c,(f i).routes p,rfl,rfl,((f i).routes_mono p c b).mpr h⟩
  · refine ⟨id,fun q => ⟨q.1,(f q.1).routes.symm q.2⟩,?_⟩
    rintro _ _ b ⟨i,c,q,rfl,rfl,h⟩
    obtain ⟨p,rfl⟩ := (f i).routes.surjective q
    refine ⟨i,c,p,rfl,?_,((f i).routes_mono p c b).mp h⟩
    exact congrArg (fun v => Sigma.mk i v) ((f i).routes.symm_apply_apply p)

end
end FirstBatch.II.Net.Realization

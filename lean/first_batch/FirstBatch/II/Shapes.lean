import FirstBatch.II.Routing

/-! # The actual finite family of networks of an expression -/

namespace FirstBatch.II
noncomputable section

namespace Layer

structure Drawing {X Y : Type} (L : Layer X Y) where
  parallel : L.P.Realization
  series : L.S.Realization

variable {X Y I : Type} {L M : Layer X Y}

def Drawing.join (l : Drawing L) (m : Drawing M) : Drawing (L.join M) :=
  ⟨l.parallel.parallel m.parallel,l.series.series m.series⟩

def Drawing.chart (l : Drawing L) : L.chart.net.Realization := l.parallel.series l.series

def Drawing.blocks {F : I → Layer X Y} (f : ∀ i, Drawing (F i)) :
    ∀ w : Blocks I, Drawing (w.build F)
  | .last i => f i
  | .cons i t => (f i).join (blocks f t)

end Layer

namespace Expr

/-- Every expression yields a drawing with the same physical edges and
a one-to-one correspondence between all path records and graph paths. -/
def realization : ∀ (a : Expr) (i : a.compile.I), (a.compile.F i).net.Realization
  | .B,i => .bundle ((show ℕ from i)+1) (Nat.succ_pos _)
  | .L a,w => (Layer.Drawing.blocks
      (F := fun i => (a.compile.F i).blockL)
      (fun i => ⟨.bundle 1 (by decide),a.realization i⟩) w).chart
  | .R a,w => (Layer.Drawing.blocks
      (F := fun i => (a.compile.F i).blockR)
      (fun i => ⟨a.realization i,.bundle _ (a.compile.F i).pos⟩) w).chart

variable (a : Expr)

abbrev Shapes (n : ℕ) := { i : a.compile.I // a.compile.width i = n }

theorem shapes_finite (n : ℕ) : Finite (a.Shapes n) := by
  letI := a.finite.1
  exact a.compile.sep.finite_shapes n

theorem shapes_nonempty {n : ℕ} (hn : 0 < n) : Nonempty (a.Shapes n) := by
  obtain ⟨i,hi⟩ := a.compile.every _ hn
  exact ⟨i,hi⟩

def networks (n : ℕ) (i : a.Shapes n) : Network := (a.realization i).network

theorem shape_cut {n : ℕ} (i : a.Shapes n) :
    (a.networks n i).cutValue = a.compile.value i :=
  (a.realization i).cutValue

theorem maximum_cut {n : ℕ} (hn : 0 < n) :
    IsGreatest (Set.range (fun i => (a.networks n i).cutValue)) (a.compile.k n) := by
  obtain ⟨h,⟨i,hi,hv⟩⟩ := a.compile.maximum hn
  refine ⟨⟨⟨i,hi⟩,(a.shape_cut ⟨i,hi⟩).trans hv⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  exact (a.shape_cut j).trans_le (h _ j.property)

theorem real_queries {n : ℕ} (hn : 0 < n) :
    SameCost (a.compile.task n) (Network.queries (a.networks n)) := by
  apply (a.compile.sep.paths (a.compile.every n hn)).trans
  exact Net.Realization.path_queries (F := atLength a.compile.F n)
    (fun i => a.realization i)

theorem network_index {n : ℕ} (hn : 0 < n) :
    SameCost (Network.queries (a.networks n)) (indexTask (a.compile.k n)) := by
  letI := a.shapes_finite n
  letI := a.shapes_nonempty hn
  obtain ⟨k,hk,h⟩ := Network.path_queries (a.networks n)
  exact hk.unique (a.maximum_cut hn) ▸ h

/-- The two reductions can thus be composed through the original finite
network game of Lemma 2, taking K to be the genuine maximum minimum cut. -/
theorem graph_index {n : ℕ} (hn : 0 < n) :
    SameCost (a.compile.task n) (indexTask (a.compile.k n)) :=
  (a.real_queries hn).trans (a.network_index hn)

end Expr
end
end FirstBatch.II

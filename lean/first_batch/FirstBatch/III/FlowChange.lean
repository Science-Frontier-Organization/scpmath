import FirstBatch.III.Flow

/-! # Augmenting a free arc and moving slack through occupied arcs

For the layered network, changing one row of the middle flow suffices
to construct a cut certificate. Every update is a feasible real flow.
-/

noncomputable section
open Finset
namespace FirstBatch.III.Network.Flow

variable {d : ℕ} {p q : Law (Word d)} {f : Flow p q} {x y u : Word d}

lemma perturb (f : Flow p q) (x : Word d) (a : Word d → ℝ)
    (hn : ∀ j, 0 ≤ f.edge x j + a j)
    (hp : ∀ j, r x j ≠ 0 → a j = 0)
    (hr : ∑ j, a j ≤ f.left x)
    (hc : ∀ j, a j ≤ f.right j) :
    ∃ g : Flow p q,
      (∀ i j, g.edge i j = f.edge i j + if i = x then a j else 0) ∧
      (∀ i, g.row i = f.row i + if i = x then ∑ j, a j else 0) ∧
      (∀ j, g.col j = f.col j + a j) ∧
      g.value = f.value + ∑ j, a j := by
  let b (i j : Word d) := f.edge i j + if i = x then a j else 0
  have rows (i) : ∑ j, b i j = f.row i + if i = x then ∑ j, a j else 0 := by
    by_cases e : i = x <;> simp [b,row,e,sum_add_distrib]
  have cols (j) : ∑ i, b i j = f.col j + a j := by
    simp [b,col,sum_add_distrib]
  have bound (i) : ∑ j, b i j ≤ p i := by
    rw [rows]
    split_ifs with e
    · subst i
      exact add_le_of_le_sub_left hr
    · rw [add_zero]; exact f.sink i
  have limit (j) : ∑ i, b i j ≤ q j := by
    rw [cols]
    exact add_le_of_le_sub_left (hc j)
  have nn (i j) : 0 ≤ b i j := by
    by_cases e : i = x
    · simpa [b,e] using hn j
    · simpa [b,e] using f.nonneg i j
  have pure (i j) (h : r i j ≠ 0) : b i j = 0 := by
    by_cases e : i = x
    · subst i
      simp [b,hp j h,f.pure _ _ h]
    · simp [b,e,f.pure _ _ h]
  let g : Flow p q := ⟨b,nn,pure,bound,limit⟩
  refine ⟨g,fun _ _ => rfl,rows,cols,?_⟩
  change ∑ i, ∑ j, b i j = _
  simp [rows,sum_add_distrib,value]

/-- A maximum flow cannot leave free capacity at both ends of a pure arc. -/
theorem saturated (h : f.Maximum) (hr : r x y = 0) (hy : 0 < f.right y) :
    f.left x = 0 := by
  by_contra e
  let δ := min (f.left x) (f.right y)
  have hd : 0 < δ := lt_min ((f.left_nonneg x).lt_of_ne (Ne.symm e)) hy
  let a := fun j => if j = y then δ else 0
  have ha : ∑ j, a j = δ := by simp [a]
  have hn (j) : 0 ≤ f.edge x j + a j :=
    add_nonneg (f.nonneg x j) (by unfold a; split; exacts [hd.le,le_rfl])
  have hp (j) (hj : r x j ≠ 0) : a j = 0 :=
    if_neg (fun g => hj (by rw [g,hr]))
  have hc (j) : a j ≤ f.right j := by
    by_cases hj : j = y
    · simp [a,hj,δ]
    · simpa [a,hj] using f.right_nonneg j
  obtain ⟨g,_,_,_,he⟩ := perturb f x a hn hp (ha.trans_le (min_le_left ..)) hc
  linarith only [h g,he,ha,hd]

/-- Move some flow from u to y, preserving every positive middle arc. -/
theorem transfer (hr : r x y = 0) (hy : 0 < f.right y) (hu : 0 < f.edge x u) :
    ∃ g : Flow p q, (∀ i, g.row i = f.row i) ∧
      (∀ i j, 0 < f.edge i j → 0 < g.edge i j) ∧ 0 < g.right u := by
  by_cases e : u = y
  · exact ⟨f,fun _ => rfl,fun _ _ => id,e.symm ▸ hy⟩
  let δ := min (f.edge x u) (f.right y) / 2
  have hd : 0 < δ := half_pos (lt_min hu hy)
  have hu' : δ < f.edge x u := (half_lt_self (lt_min hu hy)).trans_le (min_le_left ..)
  have hy' : δ ≤ f.right y := (half_lt_self (lt_min hu hy)).le.trans (min_le_right ..)
  let a := fun j => (if j = y then δ else 0) - (if j = u then δ else 0)
  have ha : ∑ j, a j = 0 := by simp [a,sum_sub_distrib]
  have pos (j) (hj : 0 < f.edge x j) : 0 < f.edge x j + a j := by
    by_cases g : j = u
    · subst j
      simp [a,e,sub_pos.mpr hu',hu']
    · exact add_pos_of_pos_of_nonneg hj (by simp [a,g]; split; exacts [hd.le,le_rfl])
  have hn (j) : 0 ≤ f.edge x j + a j := by
    by_cases g : j = u
    · subst j; exact (pos _ hu).le
    · exact add_nonneg (f.nonneg x j) (by simp [a,g]; split; exacts [hd.le,le_rfl])
  have hp (j) (hj : r x j ≠ 0) : a j = 0 := by
    have gy : j ≠ y := fun g => hj (by rw [g,hr])
    have gu : j ≠ u := fun g => hu.ne' (by rw [←g]; exact f.pure x j hj)
    simp [a,gy,gu]
  have hc (j) : a j ≤ f.right j := by
    refine (sub_le_self _ (by split; exacts [hd.le,le_rfl])).trans ?_
    by_cases g : j = y
    · simpa [g] using hy'
    · simpa [g] using f.right_nonneg j
  obtain ⟨g,he,hw,hc',_⟩ := perturb f x a hn hp (ha.trans_le (f.left_nonneg x)) hc
  refine ⟨g,fun i => by simp [hw,ha],?_,?_⟩
  · intro i j h
    rw [he]
    split_ifs with e'
    · subst i; exact pos j h
    · simpa using h
  · have hau : a u = -δ := by simp [a,e]
    rw [right,hc',hau]
    have h : f.col u ≤ q u := f.source u
    linarith

end FirstBatch.III.Network.Flow

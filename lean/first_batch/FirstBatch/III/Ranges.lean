import FirstBatch.III.Band

/-! # Sharp ranges in linear arithmetic work

Each recursive descent computes the next reachable interval. Each return
intersects the saved interval with the exact preimage of the tightened
successor. The recursion retains one result for each coordinate. -/

noncomputable section
namespace FirstBatch.III.Adjacent

open Band
variable {n : ℕ}

abbrev Inputs (n : ℕ) := Fin n → Meter Band

def scan : (n : ℕ) → Band → Inputs n → Inputs n → Meter (Fin (n+1) → Band)
  | 0,A,_,_ => pure (fun _ => A)
  | n+1,A,J,D => do
    let j ← J 0
    let d ← D 0
    let Y ← forward A d j
    let tail ← scan n Y (Fin.tail J) (Fin.tail D)
    let X ← backward A d (tail 0)
    pure (Fin.cons X tail)

def fits (A : Band) (J D : Inputs n) (x : Profile n) : Prop :=
  A.has (x 0) ∧ ∀ j, (J j).val.has (x j.succ) ∧ (D j).val.has (x j.castSucc - x j.succ)

private theorem fits_tail (A : Band) (J D : Inputs (n+1))
    (x : Profile (n+1)) (h : fits A J D x) :
    fits (forward A (D 0).val (J 0).val).val (Fin.tail J) (Fin.tail D) (Fin.tail x) := by
  refine ⟨(forward_has ..).mpr ⟨(h.2 0).1,x 0,h.1,(h.2 0).2⟩,fun j => ?_⟩
  exact h.2 j.succ

private theorem fits_cons (A : Band) (J D : Inputs (n+1)) (x : ℝ) (y : Profile n)
    (hx : A.has x) (hd : (D 0).val.has (x-y 0))
    (hy : fits (forward A (D 0).val (J 0).val).val (Fin.tail J) (Fin.tail D) y) :
    fits A J D (Fin.cons x y) := by
  refine ⟨by simpa only [Fin.cons_zero] using hx,?_⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ]
    exact ⟨((forward_has ..).mp hy.1).1,hd⟩
  | succ j =>
    simp only [← Fin.succ_castSucc,Fin.cons_succ]
    exact hy.2 j

theorem scan_has (A : Band) (J D : Inputs n) (i : Fin (n+1)) (v : ℝ) :
    ((scan n A J D).val i).has v ↔ ∃ x, fits A J D x ∧ x i = v := by
  induction n generalizing A v with
  | zero =>
    change A.has v ↔ _
    rw [show i = 0 by apply Fin.ext; simp]
    constructor
    · exact fun h => ⟨fun _ => v,⟨h,fun j => Fin.elim0 j⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact hx.1
  | succ n ih =>
    let Y := (forward A (D 0).val (J 0).val).val
    let T := (scan n Y (Fin.tail J) (Fin.tail D)).val
    have ht := ih Y (Fin.tail J) (Fin.tail D)
    change ((Fin.cons (backward A (D 0).val (T 0)).val T : Fin (n+2) → Band) i).has v ↔ _
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,backward_has]
      constructor
      · rintro ⟨hx,y,hy,hd⟩
        obtain ⟨ys,hys,rfl⟩ := (ht 0 y).mp hy
        exact ⟨_,fits_cons A J D v ys hx hd hys,Fin.cons_zero ..⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨hx.1,x (0 : Fin (n+1)).succ,(ht 0 _).mpr ⟨_,fits_tail A J D x hx,rfl⟩,(hx.2 0).2⟩
    | succ i =>
      rw [Fin.cons_succ]
      constructor
      · intro h
        obtain ⟨y,hy,rfl⟩ := (ht i v).mp h
        obtain ⟨x,hx,hd⟩ := ((forward_has ..).mp hy.1).2
        exact ⟨_,fits_cons A J D x y hx hd hy,Fin.cons_succ ..⟩
      · rintro ⟨x,hx,rfl⟩
        exact (ht i _).mpr ⟨_,fits_tail A J D x hx,rfl⟩

theorem scan_work (A : Band) (J D : Inputs n)
    (hj : ∀ i, (J i).work = 6) (hd : ∀ i, (D i).work = 6) :
    (scan n A J D).work = 24*n := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    let Y := (forward A (D 0).val (J 0).val).val
    change (J 0).work + ((D 0).work + (6 + ((scan n Y (Fin.tail J) (Fin.tail D)).work +
      (6+0)))) = _
    rw [hj,hd,ih Y (Fin.tail J) (Fin.tail D) (fun i => hj i.succ) (fun i => hd i.succ)]
    omega

def ranges (H : Tables n) : Meter (Fin (n+1) → Band) := do
  let A ← make (H.p₀ 0) (H.p₁ 0)
  scan n A (fun i => make (H.p₀ i.succ) (H.p₁ i.succ)) (fun j => make (H.a₀ j) (H.a₁ j))

theorem ranges_work (H : Tables n) : (ranges H).work = 6 + 24*n := by
  change 6 + (scan n (make (H.p₀ 0) (H.p₁ 0)).val
    (fun i => make (H.p₀ i.succ) (H.p₁ i.succ))
    (fun j => make (H.a₀ j) (H.a₁ j))).work = _
  rw [scan_work _ _ _ (fun _ => rfl) (fun _ => rfl)]

/-- The range of each coordinate is exactly the interval computed by the
two passes, even if the simultaneous constraints are infeasible. -/
theorem ranges_exact {H : Tables n} (hc : Consistent H) (i : Fin (n+1)) (v : ℝ) :
    ((ranges H).val i).has v ↔ ∃ w, report w = H ∧ Pure w ∧ phi w i = v := by
  let J : Inputs n := fun i => make (H.p₀ i.succ) (H.p₁ i.succ)
  let D : Inputs n := fun j => make (H.a₀ j) (H.a₁ j)
  let A := (make (H.p₀ 0) (H.p₁ 0)).val
  have h (x : Profile n) : fits A J D x ↔ pureConstraints H x := by
    simp only [A,J,D,fits,make_has,pureConstraints]
    constructor
    · rintro ⟨h₀,h₁⟩
      exact ⟨Fin.cases h₀ (fun i => (h₁ i).1),fun j => (h₁ j).2⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁ 0,fun j => ⟨h₁ j.succ,h₂ j⟩⟩
  change ((scan n A J D).val i).has v ↔ _
  rw [scan_has]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨w,hw,hφ,hp⟩ := (proposition2 hc x).mpr ((h x).mp hx)
    exact ⟨w,hw,hp,congrFun hφ _⟩
  · rintro ⟨w,hw,hp,rfl⟩
    exact ⟨phi w,(h _).mpr ((proposition2 hc _).mp ⟨w,hw,rfl,hp⟩),rfl⟩

def feasible (H : Tables n) : Meter Bool := do
  let B ← ranges H
  op (decide ((B 0).lo ≤ (B 0).hi))

theorem feasible_work (H : Tables n) : (feasible H).work = 7 + 24*n := by
  change (ranges H).work + 1 = _
  rw [ranges_work]
  omega

theorem feasible_exact {H : Tables n} (hc : Consistent H) :
    (feasible H).val = true ↔ ∃ w, report w = H ∧ Pure w := by
  change decide (((ranges H).val 0).lo ≤ ((ranges H).val 0).hi) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨w,hw,hp,_⟩ := (ranges_exact hc 0 _).mp ⟨le_rfl,h⟩
    exact ⟨w,hw,hp⟩
  · rintro ⟨w,hw,hp⟩
    exact has_nonempty ((ranges_exact hc 0 _).mpr ⟨w,hw,hp,rfl⟩)

end FirstBatch.III.Adjacent

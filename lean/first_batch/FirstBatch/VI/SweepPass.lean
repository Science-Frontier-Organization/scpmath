import FirstBatch.VI.Sweep

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

/-! An entire left-to-right transduction is implemented by repeated
one-cell transitions and a return to the left boundary. The finite control
can initialize its state before the scan, independently of the caller. -/
variable {σ : Type} {n w : ℕ} {x : Tape n} {p q r : State σ w}
  {t u : List (Fin n)} {a b : Cmd σ} {l k : List (Cmd σ)}

theorem iterate {g : σ → View → Bool} (f : ℕ → State σ w) (m : ℕ)
    (forward : ∀ i < m, g (f i).aux ((f i).see n) = true)
    (done : g (f m).aux ((f m).see n) = false)
    (steps : ∀ i < m, Run x a (f i) (f (i+1)) []) :
    Run x (.loop g a) (f 0) (f m) [] := by
  suffices ∀ j i, i+j=m → Run x (.loop g a) (f i) (f m) [] from this m 0 (by omega)
  intro j
  induction j with
  | zero =>
    intro i hi
    rw [Nat.add_zero] at hi
    subst i
    exact .stop done
  | succ j ih =>
    intro i hi
    have b : i < m := by omega
    exact Run.step (forward i b) (steps i b) (ih _ (by omega))

def set (u : σ) : Cmd σ := .act fun _ v => (u,retain v)

theorem reset (x : Tape n) (p : State σ w) (u : σ) :
    Run x (set u) p {p with aux := u} [] := by
  have e : applyEdit n (fun _ v => (u,retain v)) p = {p with aux := u} := go_stay p u n
  rw [←e]
  exact .act ..

def rewind : Cmd σ :=
  .loop (fun _ v => !v.left) (.act (fun s v => (s,retain v .left)))

theorem back_to_zero (x : Tape n) (p : State σ w) :
    Run x rewind p {p with head := ⟨0,by have := p.head.isLt; omega⟩} [] := by
  let f := fun j : ℕ => {p with head := (⟨p.head.val - j,by have := p.head.isLt; omega⟩ : Fin w)}
  have ini : f 0 = p := rfl
  have out : f p.head.val = {p with head := ⟨0,by have := p.head.isLt; omega⟩} := by
    simp [f]
  rw [←out]
  change Run x rewind (f 0) (f p.head.val) []
  apply iterate
  · intro i hi
    simp [f,State.see,Nat.sub_ne_zero_of_lt hi]
  · simp [f,State.see]
  · intro i _
    have e : applyEdit n (fun s v => (s,retain v .left)) (f i) = f (i+1) := by
      have hw {a : Bits w} (j : Fin w) : write a j (a j) = a := by
        funext l
        by_cases h : l = j <;> simp [write,h]
      simp only [applyEdit,f,State.go,State.see,retain,headStep,hw,Nat.sub_sub]
    rw [←e]
    exact .act ..

abbrev Delta (σ : Type) := σ → Bool → Bool → Bool → σ × Bool × Bool

def tick (f : Delta σ) (d : Motion) (s : σ) (v : View) : σ × Edit :=
  let y := f s v.work v.address v.lengthBit
  (y.1,⟨y.2.1,y.2.2,d⟩)

def pass (s : σ) (f : Delta σ) : Cmd σ :=
  set s ⨾ .loop (fun _ v => !v.right) (.act (tick f .right)) ⨾
    .act (tick f .stay) ⨾ rewind

theorem pass_det (s : σ) (f : Delta σ) : (pass s f).det = true := rfl

def partialBits (a b : Bits w) (j : ℕ) : Bits w :=
  fun k => if k.val < j then b k else a k

theorem at_current (a b : Bits w) (i : Fin w) :
    partialBits a b i.val i = a i := if_neg (Nat.lt_irrefl _)

theorem patched (a b : Bits w) (i : Fin w) :
    write (partialBits a b i.val) i (b i) = partialBits a b (i.val+1) := by
  funext j
  by_cases h : j = i
  · simp [h,write,partialBits]
  · have e : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp [write,partialBits,h,e]

theorem completed (a b : Bits w) : partialBits a b w = b := by
  funext j
  exact if_pos j.isLt

theorem pass_run (hw : 0 < w) (x : Tape n) (s : σ) (f : Delta σ)
    (A B C D : Bits w) (g : ℕ → σ)
    (steps : ∀ i : Fin w, f (g i.val) (A i) (B i) (n.testBit i.val) =
      (g (i.val+1),C i,D i)) :
    Run x (pass (g 0) f) ⟨s,⟨0,hw⟩,A,B⟩ ⟨g w,⟨0,hw⟩,C,D⟩ [] := by
  let h (j : ℕ) : Fin w := ⟨min j (w-1),by omega⟩
  let st (j : ℕ) : State σ w := ⟨g j,h j,partialBits A C j,partialBits B D j⟩
  have val (j : ℕ) (hj : j < w) : (h j).val = j := Nat.min_eq_left (by omega)
  have act (j : ℕ) (hj : j < w) (d : Motion) (move : headStep (h j) d = h (j+1)) :
      Run x (.act (tick f d)) (st j) (st (j+1)) [] := by
    have E : applyEdit n (tick f d) (st j) = st (j+1) := by
      have k := steps (h j)
      rw [val _ hj] at k
      have eq (a b : Bits w) : partialBits a b j (h j) = a (h j) :=
        if_neg (by rw [val _ hj]; exact Nat.lt_irrefl _)
      have wr (a b : Bits w) : write (partialBits a b j) (h j) (b (h j)) =
          partialBits a b (j+1) := by simpa only [val _ hj] using patched a b (h j)
      simp only [applyEdit,st,tick,State.see,val _ hj,eq,k,State.go,move,wr]
    rw [←E]
    exact .act ..
  refine join (reset x _ (g 0)) ?_
  have ini : st 0 = (⟨g 0,⟨0,hw⟩,A,B⟩ : State σ w) := by
    have z : h 0 = ⟨0,hw⟩ := Fin.ext (val 0 hw)
    have e (a b : Bits w) : partialBits a b 0 = a := by funext i; simp [partialBits]
    simp only [st,z,e]
  change Run x _ (⟨g 0,⟨0,hw⟩,A,B⟩ : State σ w) _ _
  rw [← ini]
  refine join (q:=st (w-1)) ?_ ?_
  · apply iterate (f:=st)
    · intro j hj
      simp only [st,State.see,val _ (by omega : j < w),Bool.not_eq_true',decide_eq_false_iff_not]
      omega
    · simp [st,State.see,val _ (by omega : w-1 < w),Nat.sub_add_cancel hw]
    · intro i hi
      apply act _ (by omega)
      apply Fin.ext
      simp only [headStep,val _ (by omega : i < w),val _ (by omega : i+1 < w)]
      omega
  · have m := act (w-1) (by omega) .stay (by apply Fin.ext; simp [h,headStep])
    rw [Nat.sub_add_cancel hw] at m
    refine join m ?_
    simpa only [st,completed] using back_to_zero x (st w)

#print axioms pass_run
end FirstBatch.VI.Sweep

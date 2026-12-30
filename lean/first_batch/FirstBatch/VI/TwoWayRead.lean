import FirstBatch.VI.TwoWayLength

/-! # The bit delivered at the marked work cell is the indexed bit. -/
namespace FirstBatch.VI.Textbook.Shuttle
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

variable {A : Machine} {n : ℕ} {x : Tape n}


theorem lookup (x : Tape n) (q : A.Config n) (a : ℕ) (i : Fin (n+1))
    (d : Bits (A.W n)) (f : Bool) (fit : a < 2^(A.W n))
    (read : (if f then q.2.2.2 else d) = Sweep.bin _ a) :
    Flow x (atHead q i d (origin A n) (.scan f true))
      (base q (Sweep.bin _ n) (.issue (bits x (i.val+a)))) := by
  induction a generalizing i d f with
  | zero =>
    have walk := scan x q i d 0 f fit read
    rw [finish,if_pos (.inl rfl)] at walk
    exact walk.then_do (restore ..)
  | succ a ih =>
    have walk := scan x q i d (a+1) f fit read
    by_cases hi : i.val = n
    · have ans : bits x (i.val+(a+1)) = bits x i.val := by
        simp only [bits,dif_neg (by omega : ¬i.val+(a+1)<n),dif_neg (by omega : ¬i.val<n)]
      rw [finish,if_pos (.inr hi)] at walk
      rw [ans]
      exact walk.then_do (restore ..)
    · have hi' : (headStep i .right).val = i.val+1 :=
        Nat.min_eq_left (by have := i.isLt; omega)
      have sub : diff (A.W n) (a+1) = Sweep.bin _ a := decrement (Nat.succ_pos a)
      rw [finish,if_neg (by omega)] at walk
      have rest := ih (headStep i .right) (diff (A.W n) (a+1)) false (by omega) sub
      rw [show (headStep i .right).val+a = i.val+(a+1) by omega] at rest
      exact walk.then_do ((toLeft x q _ _ false none _).then_do rest)

def answer (x : Tape n) (q : A.Config n) := bits x (addressOf q.2.2.2)

/-- No initial value is required on the scratch counter. A pending
out-of-bounds access reaches the right marker, even for the empty word. -/
theorem deliver (x : Tape n) (q : A.Config n) (d : Bits (A.W n)) (live : ¬A.accepts n q) :
    Flow x (base q d .entry) (base q (Sweep.bin _ n) (.issue (answer x q))) := by
  have r : q.2.2.2 = Sweep.bin (A.W n) (addressOf q.2.2.2) := by
    funext i
    exact ((digit_test _ _).symm.trans (digit_correct _ i)).symm
  have w := lookup x q _ 0 d true (addr_lt _) r
  rw [Fin.val_zero,Nat.zero_add] at w
  exact (mark x q d live).then_do ((toLeft x q _ _ true none _).then_do w)

theorem valid_move (q u : A.Config n) :
    (∃ t, A.move x q u t) ↔ ¬A.accepts n q ∧
      ∃ r, allowed A q.1 (A.view n q) (answer x q) r ∧ A.applyRule n q r = u := by
  constructor
  · rintro ⟨t,b,⟨z,r,hr,hg,hv,hb,ht⟩,hs⟩
    refine ⟨z,r,⟨hr,hg,hv,?_⟩,ht⟩
    cases b with
    | none => exact .inl hb
    | some b =>
      have h : answer x q = b := hs.1
      exact .inr (hb.trans (congrArg some h.symm))
  · rintro ⟨z,r,⟨hr,hg,hv,hb⟩,ht⟩
    rcases hb with e|e
    · exact ⟨[],none,⟨z,r,hr,hg,hv,e,ht⟩,rfl⟩
    · exact ⟨_,some (answer x q),⟨z,r,hr,hg,hv,e,ht⟩,rfl,rfl⟩

theorem issue (q : A.Config n) (live : ¬A.accepts n q) (s : S A n) :
    (table A).Step x (base q (Sweep.bin _ n) (.issue (answer x q))) s ↔
      ∃ u t, A.move x q u t ∧ base u (Sweep.bin _ n) .entry = s := by
  have fresh (r : Rule A.controls) :
      let p := base q (Sweep.bin _ n) (.issue (answer x q))
      p.go (resume r (p.see x)) = base (A.applyRule n q r) (Sweep.bin _ n) .entry := by
    simp only [base,Cfg.go,Cfg.see,resume,stay,Machine.applyRule]
    rfl
  constructor
  · rintro ⟨_,e,h,rfl⟩
    change ∃ r, allowed A q.1 (A.view n q) (answer x q) r ∧ _ at h
    obtain ⟨r,v,rfl⟩ := h
    obtain ⟨t,g⟩ := (valid_move (x:=x) q (A.applyRule n q r)).mpr ⟨live,r,v,rfl⟩
    exact ⟨_,t,g,(fresh r).symm⟩
  · rintro ⟨u,t,h,rfl⟩
    obtain ⟨_,r,v,rfl⟩ := (valid_move q u).mp ⟨t,h⟩
    refine ⟨?_,resume r ((base q (Sweep.bin _ n) (.issue (answer x q))).see x),?_,fresh r⟩
    · exact fun h => by cases h.2
    · exact ⟨r,v,rfl⟩

#print axioms deliver

end FirstBatch.VI.Textbook.Shuttle

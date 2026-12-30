import FirstBatch.VI.SweepRead

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

open Counter
variable {J L i n : ℕ}
variable {r : R} {a : ℕ} {x : Tape n} {h : 0 < L} {q : State (Aux J) ((J+1)*L)} {t : List (Fin n)}

/-- Largest statically mentioned register. There are no indirect
references into the store. -/
def width : Code → ℕ
  | .skip => 0
  | .inc i | .dec i | .query i => i
  | .seq a b | .pick a b => max (width a) (width b)
  | .cond i a b => max i (max (width a) (width b))
  | .loop i c => max i (width c)

def Fits (L : ℕ) (r : R) : Prop := ∀ i, r i < 2^L

theorem Fits.write {v : ℕ} (h : Fits L r) (i : ℕ) (hv : v < 2^L) :
    Fits L (Function.update r i v) := by
  intro j
  by_cases eq : j=i
  · subst j
    rw [Function.update_self]
    exact hv
  · rw [Function.update_of_ne eq]
    exact h j

theorem fits_init {n : ℕ} (fit : n < 2^L) : Fits L (init n) :=
  Fits.write (fun _ => Nat.two_pow_pos _) 0 fit

theorem fit_after {c : Code} {s : R} (hl : 0 < L)
    (v : Exec (2^L) x c r s t) (fit : Fits L r) : Fits L s := by
  induction v with
  | skip | stop => exact fit
  | inc _ _ b => exact fit.write _ b
  | dec _ i => exact fit.write _ ((Nat.sub_le ..).trans_lt (fit i))
  | query => exact fit.write _ ((Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow hl.ne'))
  | seq _ _ ih jh | step _ _ _ ih jh => exact jh (ih fit)
  | zero _ _ ih | pos _ _ ih | left _ ih | right _ ih => exact ih fit

def branch (J i : ℕ) (yes no : Cmd (Aux J)) :=
  work J i .test ⨾ .cond flag (set (0,false) ⨾ yes) no

def repeatBody (J i : ℕ) (c : Cmd (Aux J)) :=
  .loop again (c ⨾ work J i .test) ⨾ set (0,false)

def lower (J : ℕ) : Code → Cmd (Aux J)
  | .skip => idle
  | .inc i => increment J i
  | .dec i => decrement J i
  | .query i => read J i
  | .seq a b => lower J a ⨾ lower J b
  | .cond i a b => branch J i (lower J a) (lower J b)
  | .loop i a => work J i .test ⨾ repeatBody J i (lower J a)
  | .pick a b => .pick (lower J a) (lower J b)

theorem det_lower (J : ℕ) (c : Code) : (lower J c).det = c.det := by
  induction c with
  | seq a b ih jh | cond _ a b ih jh =>
    simp [lower,branch,Cmd.det,work,pass_det,Code.det,ih,jh,set]
  | loop i a ih =>
    simp [lower,repeatBody,Cmd.det,work,pass_det,Code.det,ih,set]
  | _ => rfl

abbrev base (J : ℕ) (h : 0 < L) (r : R) := home J h r 0 false
abbrev checked (J i : ℕ) (h : 0 < L) (r : R) := home J h r 0 (decide (r i = 0))

theorem branch_iff (hi : i ≤ J) (fit : Fits L r) (c d : Cmd (Aux J)) :
    Run x (branch J i c d) (base J h r) q t ↔
      Run x (if r i = 0 then c else d) (base J h r) q t := by
  rw [branch,then_iff (test_run hi h x 0 false (fit i)) rfl,cond_iff]
  simp only [flag,home,decide_eq_true_eq]
  by_cases e : r i = 0
  · rw [if_pos e,if_pos e]
    exact then_iff (reset x _ _) rfl
  · simp [e,base,home]

theorem assoc {a b c : Cmd (Aux J)} {p : State (Aux J) ((J+1)*L)} :
    Run x ((a ⨾ b) ⨾ c) p q t ↔ Run x (a ⨾ b ⨾ c) p q t := by
  constructor
  · rintro h
    cases h with
    | seq s w =>
      cases s with
      | seq r v => rw [List.append_assoc]; exact .seq r (.seq v w)
  · rintro h
    cases h with
    | seq s w =>
      cases w with
      | seq r v => rw [←List.append_assoc]; exact .seq (.seq s r) v

theorem repeat_iff (c : Cmd (Aux J)) :
    Run x (repeatBody J i c) (checked J i h r) q t ↔
    if r i = 0 then q = base J h r ∧ t = [] else
      Run x (c ⨾ work J i .test ⨾ repeatBody J i c) (base J h r) q t := by
  rw [repeatBody,seq_iff]
  by_cases z : r i = 0
  · rw [if_pos z]
    simp only [loop_iff,checked,home,again,z,decide_true,Bool.not_true,if_false]
    constructor
    · rintro ⟨_,_,_,⟨rfl,rfl⟩,g,rfl⟩
      exact (exact_iff (reset x _ _) rfl).mp g
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,_,_,⟨rfl,rfl⟩,reset x _ _,rfl⟩
  · rw [if_neg z]
    change _ ↔ Run x (c ⨾ work J i .test ⨾
      (.loop again (c ⨾ work J i .test) ⨾ set (0,false))) (base J h r) q t
    rw [←assoc,←assoc,seq_iff]
    simp only [loop_iff,checked,base,home,again,z,decide_false,Bool.not_false,if_true]

#print axioms fit_after
#print axioms repeat_iff
end FirstBatch.VI.Sweep

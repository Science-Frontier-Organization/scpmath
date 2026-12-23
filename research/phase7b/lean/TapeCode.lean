import TapePack
import PackedSyntax

namespace Phase7B.TapeMachine
open Probe Uniform

theorem address_zero (w : Nat) : addressOf (w:=w) (fun _ => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [expand]
    change 0+2*addressOf (w:=w) (fun _ => false)=0
    rw [ih,Nat.mul_zero]

namespace Machine
variable (A : Machine)

def checkAnswer (n addr : Nat) (b : Option Bool) (q : Nat) : Action :=
  match b with
  | none => skip n q
  | some y => ⟨addr,fun v => if v=y then q else 2⟩

def valid (n : Nat) (r : Raw) (t : Rule A.controls) :=
  r.ctrl = t.source.val ∧ t.see=r.see (A.radix n) n
instance (n r t) : Decidable (A.valid n r t) := by unfold valid; infer_instance

def useRule (n : Nat) (r : Raw) (t : Rule A.controls) :=
  if A.valid n r t then
    checkAnswer n r.addr t.answer (A.enc n (r.step (A.radix n) t))
  else skip n 2

def selectRule (n : Nat) (r : Raw) : List (Rule A.controls) → Nat → Action
  | [], _ => skip n 2
  | t::ts, v => if v=0 then A.useRule n r t else selectRule n r ts (v-1)

def action (e : Env) : Action :=
  if e.here=0 then skip e.length (A.enc e.length ⟨0,1,0,0⟩)
  else A.selectRule e.length (Raw.unpack (A.radix e.length) e.here) A.rules e.choice

theorem code_start (n v) :
    A.action (regs n 0 v)=skip n (A.code n (A.start n)) := by
  simp only [action,regs,if_true,code,raw,start,Nat.pow_zero,address_zero]

theorem code_action (n q v) (h : ¬A.accepts n q) :
    A.action (regs n (A.code n q) v) = A.selectRule n (A.raw n q) A.rules v := by
  obtain ⟨a,b⟩ := A.code_live n q h
  simp only [action,regs,if_neg (by omega : A.code n q≠0),b]

theorem rule_at {n r} {ls : List (Rule A.controls)} {t : Rule A.controls} (h : t∈ls) :
    ∃ v, v<ls.length ∧ A.selectRule n r ls v=A.useRule n r t := by
  induction ls with
  | nil => contradiction
  | cons a ls ih =>
    rcases List.mem_cons.mp h with rfl|u
    · exact ⟨0,Nat.succ_pos _,by simp [selectRule]⟩
    · obtain ⟨v,l,e⟩ := ih u
      exact ⟨v+1,Nat.succ_lt_succ l,by simp [selectRule,e]⟩

theorem of_select (n r) (ls : List (Rule A.controls)) (v) :
    A.selectRule n r ls v=skip n 2 ∨ ∃ t∈ls, A.selectRule n r ls v=A.useRule n r t := by
  induction ls generalizing v with
  | nil => exact .inl rfl
  | cons a ls ih =>
    rw [selectRule]
    split
    · exact .inr ⟨_,List.mem_cons_self,rfl⟩
    · rcases ih (v-1) with no|⟨t,w,e⟩
      · exact .inl no
      · exact .inr ⟨_,List.mem_cons_of_mem _ w,e⟩

theorem match_view (n q t) :
    A.valid n (A.raw n q) t ↔ t.source=q.1 ∧ t.see=A.view n q := by
  unfold valid
  rw [A.raw_view]
  change q.1.val=t.source.val ∧ _ ↔ _
  rw [← Fin.ext_iff,eq_comm (a:=q.1)]

theorem allowed (n q t) (h : t.source=q.1 ∧ t.see=A.view n q) :
    A.useRule n (A.raw n q) t =
      checkAnswer n (addressOf q.2.2.2) t.answer (A.code n (A.applyRule n q t)) := by
  rw [useRule,if_pos ((A.match_view ..).mpr h),A.raw_step]
  rfl

end Machine
end Phase7B.TapeMachine

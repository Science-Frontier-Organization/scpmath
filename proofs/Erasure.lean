import Std
/- End-value-only identification at independent retention 1/2.
The word representation, including the encoding bits, is rightmost first.
run sums over all independent retention masks. For fixed length, division
by 2^length gives expectation. The proof uses no random or numeric oracle.
-/
namespace Erasure
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev X := Fin 17
abbrev Test := X → Int
abbrev W := List Bool

def act (a : Bool) (x : X) : X :=
  if a then ⟨min 16 (x.val+3), by omega⟩ else ⟨x.val-4, by omega⟩

def pull (a : Bool) (f : Test) : Test := fun x => f x + f (act a x)
def run : W → Test → Int
 | [], f => f 10
 | a::w, f => run w (pull a f)

theorem twice (w : W) (f : Test) :
    run w (fun x => 2 * f x) = 2 * run w f := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    have e : pull a (fun x => 2 * f x) = fun x => 2 * pull a f x := by
      funext s
      simp only [pull]
      omega
    rw [run,e,ih,run]

def lift (a : Bool) (f : Test) : Test := fun x =>
  let u := act a x
  let v := act a u
  let t := act a v
  let d := act a t
  let e := act a d
  let l := act a e
  2*(f x-f u+f v-f t+f d-f e)+f l

theorem atEnd : ∀ (a : Bool) (x : X),
  act a (act a (act a (act a (act a (act a (act a x)))))) =
    act a (act a (act a (act a (act a (act a x))))) := by decide

theorem leftInv (a : Bool) (f : Test) :
    pull a (lift a f) = fun x => 2*f x := by
  funext x
  simp only [pull,lift,atEnd a x]
  omega

def Same (u v : W) := ∀ f : Test, run u f = run v f

theorem peel (a : Bool) (u v : W) (h : Same (a::u) (a::v)) : Same u v := by
  intro f
  have t := h (lift a f)
  rw [run,run,leftInv,twice,twice] at t
  omega

theorem strip (s u v : W) (h : Same (s++u) (s++v)) : Same u v := by
  induction s with
  | nil => exact h
  | cons a s ih =>
    apply ih
    exact peel a _ _ h

theorem skip (w : W) (f : Test) (p : ∀ x, 0 ≤ f x) : f 10 ≤ run w f := by
  induction w generalizing f with
  | nil => exact Int.le_refl _
  | cons a w ih =>
    have z := ih (pull a f) (fun x => Int.add_nonneg (p x) (p _))
    have y := p (act a 10)
    rw [run]
    unfold pull at *
    omega

theorem nonpos (w : W) (f : Test) (p : ∀ x, f x ≤ 0) : run w f ≤ 0 := by
  induction w generalizing f with
  | nil => exact p 10
  | cons a w ih =>
    rw [run]
    apply ih
    intro x
    have h := p x
    have g := p (act a x)
    unfold pull
    omega

def sign : Test := fun i =>
  match i.val % 6 with
  | 0 => 1
  | 3 => -1
  | _ => 0

def test (b : Bool) : Test :=
  pull false (pull true (pull true (pull (!b) (pull b sign))))

theorem certP : (∀ i, 0 ≤ test false i) ∧ 0 < test false 10 := by decide
theorem certQ : ∀ i, test true i ≤ 0 := by decide

def body (b : Bool) : W := [b,!b,true,true,false]
def block (b : Bool) : W := [false,true] ++ body b

theorem opposite (u v : W) : ¬ Same (block false ++ u) (block true ++ v) := by
  intro h
  have k := strip [false,true] (body false ++ u) (body true ++ v) h
  have eq : run u (test false) = run v (test true) := k sign
  have j := skip u (test false) certP.1
  have t := certP.2
  have r := nonpos v (test true) certQ
  omega

def payload : W → W
  | [] => []
  | b::w => block b ++ payload w
def encode (revBits : W) := block false ++ payload revBits

theorem payload_unique (u v : W) (eq : u.length = v.length)
    (h : Same (payload u) (payload v)) : u=v := by
  induction u generalizing v with
  | nil => cases v with
    | nil => rfl
    | cons a v => simp at eq
  | cons a u ih =>
    cases v with
    | nil => simp at eq
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at eq
      simp only [payload] at h
      have ab : a = b := by
        cases a <;> cases b
        · rfl
        · exact False.elim (opposite _ _ h)
        · exact False.elim (opposite (payload v) (payload u) (fun f => (h f).symm))
        · rfl
      subst b
      rw [ih v eq (strip (block a) _ _ h)]

theorem identified (u v : W) (eq : u.length = v.length)
    (h : Same (encode u) (encode v)) : u=v :=
  payload_unique u v eq (strip (block false) _ _ h)

#print axioms identified
end Erasure

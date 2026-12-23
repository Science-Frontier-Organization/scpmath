import Linear

/- Standard binary inputs with zero-based coordinates. The order agrees with Ports.coords. -/
namespace Phase7B
open Classical Phase6B.Frequency Phase6B.Eight Phase6B.Segments Phase6B.Semantic
open Phase6B.Explicit Phase6B.Boolean Phase6B.Ports Phase6B.Shift
noncomputable section

abbrev Tape (n : Nat) := Fin n → Bool
abbrev Language := (n : Nat) → Tape n → Prop
abbrev ClassOf := Language → Prop
def units (n : Nat) := (n-1)/step
def extra (n : Nat) := (n-1)%step

variable {m d l p u n : Nat}

def addr : Port m d l p → Nat
  | .seal => 0
  | .source i => 1+i.val
  | .tail i => 1+m+i.val
  | .coeff j k => 1+m+p+((l+d*m)*j.val+k.val)

def bits (x : Tape n) (a : Nat) := if h : a<n then x ⟨a,h⟩ else false

def asPorts (u p : Nat) (x : Tape n) : Word (Inputs u p) := fun a => bits x (addr a)

def hard : Language := fun n x =>
  den ≤ n ∧ target (asPorts (units n) (extra n) x)

theorem quotient {n u p : Nat} (hp : p<step) (e : lengthN u p=n) :
    units n = u ∧ extra n = p := by
  have eq : n-1=step*u+p := by rw [progression] at e; omega
  unfold units extra
  rw [eq,Nat.mul_add_div step_pos,Nat.div_eq_of_lt hp,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hp]
  exact ⟨rfl,rfl⟩

theorem fits (a : Port m d l p) :
    addr a < d*(l+d*m)+m+1+p := by
  cases a with
  | source i => simp only [addr]; omega
  | «seal» => simp only [addr]; omega
  | tail i => simp only [addr]; omega
  | coeff j k =>
    have w := Nat.mul_le_mul_left (l+d*m) j.isLt
    rw [Nat.mul_succ] at w
    rw [addr,Nat.mul_comm d (l+d*m)]
    omega

theorem location_inj (a b : Port m d l p) (h : addr a=addr b) : a=b := by
  cases a <;> cases b <;> simp only [addr] at h <;> try omega
  · congr 1; exact Fin.ext (by omega)
  · rename_i i j k v
    have eq : (l+d*m)*i.val+j.val=(l+d*m)*k.val+v.val := by omega
    have w := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have e := congrArg (fun t => t/(l+d*m)) eq
    simp only [Nat.mul_add_div w,Nat.div_eq_of_lt j.isLt,Nat.div_eq_of_lt v.isLt,
      Nat.add_zero] at e
    have key := Fin.ext e
    subst k
    have joy : j=v := Fin.ext (by omega)
    rw [joy]
  · congr 1; exact Fin.ext (by omega)
  · rfl

theorem location_onto (y : Nat) (hy : y < d*(l+d*m)+m+1+p) :
    ∃ a : Port m d l p, addr a = y := by
  by_cases h : y=0
  · exact ⟨.seal,h.symm⟩
  by_cases a : y<1+m
  · exact ⟨.source ⟨y-1, by omega⟩,by rw [addr]; simp; omega⟩
  by_cases b : y<1+m+p
  · exact ⟨.tail ⟨y-(1+m), by omega⟩,by rw [addr]; simp; omega⟩
  let r := l+d*m
  let i := y-(1+m+p)
  have small : i < d*r := by unfold i r; omega
  have pos : 0<r := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) small)
  refine ⟨.coeff ⟨i/r,(Nat.div_lt_iff_lt_mul pos).mpr small⟩ ⟨i%r,Nat.mod_lt _ pos⟩,?_⟩
  change 1+m+p + (r*(i/r)+i%r)=y
  rw [Nat.div_add_mod]
  unfold i
  omega

def number (e : lengthN u p=n) (i : Inputs u p) : Fin n :=
  ⟨addr i, by rw [← e]; exact fits i⟩

theorem num_inj (e : lengthN u p=n) (i j : Inputs u p) (a : number e i=number e j) : i=j :=
  location_inj i j (congrArg Fin.val a)

theorem num_onto (e : lengthN u p=n) (a : Fin n) : ∃ i, number e i=a := by
  have h : a.val<lengthN u p := e.symm ▸ a.isLt
  obtain ⟨i,hi⟩ := location_onto (m:=width u) (d:=degreeN) (l:=4*u) (p:=p) a.val h
  exact ⟨i,Fin.ext hi⟩

def decode (e : lengthN u p=n) (a : Fin n) : Inputs u p := (num_onto e a).choose
theorem code_back (e : lengthN u p=n) (a : Fin n) : number e (decode e a)=a :=
  (num_onto e a).choose_spec
theorem decode_inj (e : lengthN u p=n) (a b : Fin n) (h : decode e a=decode e b) : a=b :=
  (code_back e a).symm.trans ((congrArg (number e) h).trans (code_back e b))

def wordOf (e : lengthN u p=n) (w : Word (Inputs u p)) : Tape n := fun a => w (decode e a)

theorem unflatten (e : lengthN u p=n) (w : Word (Inputs u p)) :
    asPorts u p (wordOf e w)=w := by
  funext a
  have x := (number e a).isLt
  change addr a < n at x
  simp only [asPorts,bits,dif_pos x,wordOf]
  exact congrArg w (num_inj e _ _ (code_back e (number e a)))

theorem hard_iff {n u p} (big : den ≤ n) (hp : p<step) (e : lengthN u p=n)
    (w : Word (Inputs u p)) : hard n (wordOf e w) ↔ target w := by
  have ⟨a,b⟩ := quotient hp e
  unfold hard
  rw [a,b,unflatten,and_iff_right big]

#print axioms hard_iff
end
end Phase7B

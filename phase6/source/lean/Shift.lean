import Std

/- A uniform binary interpolation family without a finite-field assumption.
   The coefficient words feed a polynomial of commuting shift operators. -/
namespace Phase6B.Shift
open Classical
noncomputable section

abbrev Seq := Nat → Bool
abbrev Bits (m : Nat) := Fin m → Bool

def nilS : Seq := fun _ => false
def plus (s t : Seq) : Seq := fun i => s i ^^ t i
def times (b : Bool) (s : Seq) : Seq := fun i => b && s i
def move (s : Seq) (k : Nat) : Seq := fun i => s (i+k)
def pad {m} (x : Bits m) : Seq := fun i => if h : i<m then x ⟨i,h⟩ else false

@[simp] theorem zero_add (s : Seq) : plus nilS s = s := by funext i; simp [plus,nilS]
@[simp] theorem add_zero (s : Seq) : plus s nilS = s := by funext i; simp [plus,nilS]
@[simp] theorem cancel (s : Seq) : plus s s = nilS := by funext i; simp [plus,nilS]
@[simp] theorem cancel' (s t : Seq) : plus s (plus s t) = t := by
  funext i
  simp [plus,← Bool.xor_assoc]

theorem swap4 (a b c d : Seq) :
    plus (plus a b) (plus c d) = plus (plus a c) (plus b d) := by
  funext i
  simp only [plus]
  rw [Bool.xor_assoc, Bool.xor_assoc, ← Bool.xor_assoc (b i), Bool.xor_comm (b i),
      Bool.xor_assoc]

def act : Nat → Seq → Seq → Seq
  | 0, _, _ => nilS
  | n+1, x, s => plus (act n x s) (times (x n) (move s n))

@[simp] theorem act_nil (m) (x : Seq) : act m x nilS = nilS := by
  induction m with
  | zero => rfl
  | succ k ih => rw [act,ih,zero_add]; funext i; simp [times,move,nilS]

theorem act_plus (m) (x s t : Seq) :
    act m x (plus s t) = plus (act m x s) (act m x t) := by
  induction m with
  | zero => simp [act]
  | succ k ih =>
    simp only [act,ih]
    have dist : times (x k) (move (plus s t) k) =
        plus (times (x k) (move s k)) (times (x k) (move t k)) := by
      funext i
      exact Bool.and_xor_distrib_left _ _ _
    rw [dist]
    exact (swap4 (act k x s) _ _ _)

theorem act_xor (m) (x y s : Seq) :
    act m (plus x y) s = plus (act m x s) (act m y s) := by
  induction m with
  | zero => simp [act]
  | succ k ih =>
    simp only [act,ih]
    have dist : times (plus x y k) (move s k) =
        plus (times (x k) (move s k)) (times (y k) (move s k)) := by
      funext i
      simp [plus,times,Bool.and_comm,Bool.and_xor_distrib_left,Bool.and_xor_distrib_right]
    rw [dist,swap4]

theorem act_move (m k) (x s : Seq) :
    act m x (move s k) = move (act m x s) k := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [act,ih,act]
    funext i
    simp only [plus,move,times]
    rw [Nat.add_right_comm]

theorem act_times (m) (b : Bool) (x s : Seq) :
    act m x (times b s) = times b (act m x s) := by
  cases b
  · have e (a : Seq) : times false a = nilS := rfl
    rw [e,e,act_nil]
  · have e (a : Seq) : times true a = a := rfl
    rw [e,e]

theorem act_comm (m n) (x y s : Seq) :
    act m x (act n y s) = act n y (act m x s) := by
  induction n with
  | zero => simp [act]
  | succ n ih => rw [act,act_plus,ih,act_times,act_move,act]

theorem uses (n t) (x y z : Seq)
    (h : ∀ j<t+n, y j=z j) : act n x y t = act n x z t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [act,act]
    simp only [plus,times,move]
    rw [ih (fun j l => h j (by omega)), h (t+n) (by omega)]

def back (n : Nat) (x y : Seq) (i : Nat) : Bool :=
  if n ≤ i then
    act n x (fun j => if _h : j < i then back n x y j else false) (i-n) ^^ y (i-n)
  else false
termination_by i

theorem back_solves (n) (x y : Seq) (hn : x n=true) :
    act (n+1) x (back n x y) = y := by
  funext t
  rw [act]
  let z := fun j => if _h : j<t+n then back n x y j else false
  have e : back n x y (t+n) = (act n x z t ^^ y t) := by
    rw [back]
    simp [z]
  have h := uses n t x (back n x y) z (by intro j hj; simp [z,hj])
  simp only [plus,times,move,hn,e,h,Bool.true_and,← Bool.xor_assoc,Bool.xor_self,
             Bool.false_xor]

theorem onto (m) (x y : Seq) (hit : ∃ j<m, x j=true) :
    ∃ s, act m x s=y := by
  induction m with
  | zero => simp at hit
  | succ n ih =>
    cases e : x n with
    | true => exact ⟨_,back_solves n x y e⟩
    | false =>
      obtain ⟨j,hj,hx⟩ := hit
      have ne : j≠n := by rintro rfl; simp [e] at hx
      obtain ⟨s,hs⟩ := ih ⟨j,by omega,hx⟩
      refine ⟨s,?_⟩
      rw [act,hs,e]
      exact add_zero _

theorem distinct_onto {m} {x y : Bits m} (diff : x ≠ y) (v : Seq) :
    ∃ s, plus (act m (pad x) s) (act m (pad y) s) = v := by
  have h : ∃ i, x i ≠ y i := by
    apply Classical.byContradiction
    intro e
    exact diff (funext fun i => Classical.byContradiction fun z => e ⟨i,z⟩)
  obtain ⟨i,ne⟩ := h
  have hit : ∃ j<m, plus (pad x) (pad y) j = true := by
    refine ⟨i.val,i.isLt,?_⟩
    simp [plus,pad]
    cases a : x i <;> cases b : y i <;> simp [a,b] at ne ⊢
  obtain ⟨s,hs⟩ := onto m _ v hit
  exact ⟨s, (act_xor m _ _ s).symm.trans hs⟩

#print axioms distinct_onto
variable {m : Nat}

def horner (x : Bits m) : List Seq → Seq
  | [] => nilS
  | a::u => plus a (act m (pad x) (horner x u))

/- Constant stream s plus (X + A_z) times the supplied polynomial. -/
def joinPoly (z : Bits m) : Seq → List Seq → List Seq
  | s, [] => [s]
  | s, a::u => plus s (act m (pad z) a) :: joinPoly z a u

theorem degree (z : Bits m) (s : Seq) (u : List Seq) :
    (joinPoly z s u).length = u.length+1 := by
  induction u generalizing s with
  | nil => rfl
  | cons a l ih => simp [joinPoly,ih]

theorem reorder (a b c d e : Seq) :
    plus (plus a b) (plus c (plus d e)) =
    plus a (plus (plus c d) (plus b e)) := by
  funext i
  simp only [plus]
  generalize a i = ai
  generalize b i = bi
  generalize c i = ci
  generalize d i = di
  generalize e i = ei
  revert ai bi ci di ei
  decide

theorem eval_join (x z : Bits m) (s : Seq) (u : List Seq) :
    horner x (joinPoly z s u) =
      plus s (plus (act m (pad x) (horner x u)) (act m (pad z) (horner x u))) := by
  induction u generalizing s with
  | nil => simp [horner,joinPoly]
  | cons a l ih =>
    rw [joinPoly,horner,ih,horner,act_plus,act_plus,act_plus,act_plus,
        act_comm m m (pad x) (pad z)]
    exact reorder _ _ _ _ _

/- Interpolation on all distinct binary inputs, with infinite output streams. -/
theorem interpolate (xs : List (Bits m)) (nd : xs.Nodup) (v : Bits m → Seq) :
    ∃ u : List Seq, u.length = xs.length ∧ ∀ x∈xs, horner x u = v x := by
  induction xs generalizing v with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons z xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have can (x : Bits m) : ∃ s : Seq, x ∈ xs →
        plus (act m (pad x) s) (act m (pad z) s) = plus (v z) (v x) := by
      by_cases h : x ∈ xs
      · have ne : x ≠ z := fun e => absent (e ▸ h)
        obtain ⟨s,h'⟩ := distinct_onto ne (plus (v z) (v x))
        exact ⟨s,fun _ => h'⟩
      · exact ⟨nilS,fun k => False.elim (h k)⟩
    let w := fun x => Classical.choose (can x)
    obtain ⟨u,len,hu⟩ := ih tail w
    refine ⟨joinPoly z (v z) u,by rw [degree,len,List.length_cons],?_⟩
    intro x hx
    rw [eval_join]
    rcases List.mem_cons.mp hx with h|h
    · subst x
      simp
    · rw [hu x h,Classical.choose_spec (can x) h,cancel']

def cut (p : Nat) (s : Seq) : Bits p := fun i => s i

@[simp] theorem cut_pad {p} (x : Bits p) : cut p (pad x) = x := by
  funext i
  simp [cut,pad]

theorem finite_part (x : Bits m) (p : Nat) (u : List Seq) (t : Nat)
    (h : t+u.length*m < p) :
    horner x (u.map fun a => pad (cut p a)) t = horner x u t := by
  induction u generalizing t with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,Nat.succ_mul] at h
    have h₀ : t < p := by omega
    rw [List.map_cons,horner,horner]
    simp only [plus,pad,cut,dif_pos h₀]
    congr 1
    apply uses
    intro j hj
    exact ih j (by omega)

abbrev Seed (m d l : Nat) := Fin d → Bits (l + d*m)

def table {m d l} (a : Seed m d l) : List Seq :=
  List.ofFn fun i => pad (a i)

def sample {m d l} (a : Seed m d l) (x : Bits m) : Bits l :=
  cut l (horner x (table a))

theorem finite_interpolation {d l} (xs : List (Bits m)) (nd : xs.Nodup)
    (len : xs.length=d) (v : Bits m → Bits l) :
    ∃ a : Seed m d l, ∀ x∈xs, sample a x = v x := by
  obtain ⟨u,e,h⟩ := interpolate xs nd (fun x => pad (v x))
  have ue : u.length = d := e.trans len
  let a : Seed m d l := fun i => cut (l+d*m) (u[i.val]'(by rw [ue]; exact i.isLt))
  have eq : table a = u.map fun b => pad (cut (l+d*m) b) := by
    apply List.ext_getElem
    · simp [table,ue]
    · intro i h₁ h₂
      simp [table,a]
  refine ⟨a,?_⟩
  intro x hx
  funext i
  unfold sample cut
  rw [eq,finite_part,h x hx]
  · exact congrFun (cut_pad (v x)) i
  · rw [ue]
    exact Nat.add_lt_add_right i.isLt _

#print axioms finite_interpolation

theorem horner_add (x : Bits m) (u v w : List Seq)
    (hv : v.length = u.length) (hw : w.length = u.length)
    (e : ∀ (i : Nat) (a : i<u.length) (b : i<v.length) (c : i<w.length), w[i]'c = plus (u[i]'a) (v[i]'b)) :
    horner x w = plus (horner x u) (horner x v) := by
  induction u generalizing v w with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at hv hw
    subst v w
    simp [horner]
  | cons a u ih =>
    cases v with
    | nil => simp at hv
    | cons b v =>
      cases w with
      | nil => simp at hw
      | cons c w =>
        simp only [List.length_cons,Nat.succ.injEq] at hv hw
        have f : c = plus a b := e 0 (by simp) (by simp) (by simp)
        have h : horner x w = plus (horner x u) (horner x v) := by
          apply ih v w hv hw
          intro i ha hb hc
          exact e (i+1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb) (Nat.succ_lt_succ hc)
        rw [horner,f,h,act_plus,horner,horner,swap4]

def bitSum {I : Type} (x y : I → Bool) := fun i => x i ^^ y i

def combine {m d l} (a b : Seed m d l) : Seed m d l := fun j => bitSum (a j) (b j)

theorem sample_add {d l} (a b : Seed m d l) (x : Bits m) :
    sample (combine a b) x = bitSum (sample a x) (sample b x) := by
  have h : horner x (table (combine a b)) = plus (horner x (table a)) (horner x (table b)) := by
    apply horner_add x _ _ _ (by simp [table]) (by simp [table])
    intro i ha hb hc
    simp only [table,List.getElem_ofFn,combine]
    funext j
    by_cases e : j < l + d*m <;> simp [pad,plus,bitSum,e]
  funext i
  simp only [sample,bitSum,cut,h,plus]

theorem combine_cancel {d l} (a b : Seed m d l) : combine (combine a b) b = a := by
  funext i j
  simp [combine,bitSum,Bool.xor_assoc]

#print axioms sample_add

end
end Phase6B.Shift

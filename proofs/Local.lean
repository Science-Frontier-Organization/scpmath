import Std
/- No mathlib. Algebraic and relational steps of the C5, C9 converse.
   A finite carrier can be specified by ANY covering list (duplicates allowed).
   Blank transformations are a finite subset of the ambient carrier.
   The marked transformations need not be elements of that subset. -/
namespace LocalCut
set_option maxHeartbeats 850000

theorem repeat_on_list {α : Type} (l : List α) (x : Nat → α)
    (hx : ∀ i, x i ∈ l) : ∃ i k : Nat, x i = x (i+(k+1)) := by
  induction l generalizing x with
  | nil => have := hx 0; simp at this
  | cons a t ih =>
    by_cases h : ∃ i, x i = a
    · obtain ⟨i,hi⟩ := h
      by_cases f : ∃ k, x (i+(k+1)) = a
      · obtain ⟨k,hk⟩ := f
        exact ⟨i,k,hi.trans hk.symm⟩
      · have ht (k : Nat) : x (i+(k+1)) ∈ t :=
          (List.mem_cons.mp (hx _)).resolve_left (fun q => f ⟨k,q⟩)
        obtain ⟨j,k,hjk⟩ := ih (fun u => x (i+(u+1))) ht
        exact ⟨i+(j+1),k,hjk.trans (congrArg x (by omega))⟩
    · exact ih x (fun k => (List.mem_cons.mp (hx _)).resolve_left (fun q => h ⟨k,q⟩))

section Green
variable {M : Type}

def iter (f : M → M) (a : M) : Nat → M
  | 0 => a
  | n+1 => f (iter f a n)

theorem cancel_ladder (f g : M → M) (a : M)
    (gf : g (f a) = a) (comm : ∀ x, g (f x) = f (g x))
    (l : List M) (cover : ∀ i, iter f a i ∈ l) :
    ∃ k, iter g a (k+1) = a := by
  have step (i : Nat) : g (iter f a (i+1)) = iter f a i := by
    induction i with
    | zero => exact gf
    | succ i ih =>
      rw [iter,comm,ih,iter]
  have cancel (i j : Nat) : iter g (iter f a (i+j)) i = iter f a j := by
    induction i generalizing j with
    | zero => simp [iter]
    | succ i ih =>
      rw [iter,show i+1+j=i+(j+1) by omega,ih,step]
  obtain ⟨i,k,h⟩ := repeat_on_list l _ cover
  have u : a = iter f a (k+1) :=
    (cancel i 0).symm.trans ((congrArg (fun x => iter g x i) h).trans (cancel i (k+1)))
  exact ⟨k,(congrArg (fun x => iter g x (k+1)) u).trans (cancel (k+1) 0)⟩

/-- Finite stability, using only associativity. Here 'a' lies above 'a d'
    on the right, and in the same two-sided ideal. -/
theorem right_stable (op : M → M → M)
    (ass : ∀ x y z, op (op x y) z = op x (op y z))
    (P : M → Prop) (mul : ∀ {x y}, P x → P y → P (op x y))
    (l : List M) (fin : ∀ {x}, P x → x ∈ l)
    (a d x y : M) (ha : P a) (hd : P d) (hx : P x) (hy : P y)
    (back : a = op (op x (op a d)) y) :
    ∃ w, P w ∧ a = op (op a d) w := by
  let f := fun b => op x b
  let g := fun b => op b (op d y)
  have cover (i : Nat) : iter f a i ∈ l := by
    apply fin
    induction i with
    | zero => exact ha
    | succ i ih => exact mul hx ih
  obtain ⟨k,hk⟩ := cancel_ladder f g a
      (by dsimp [f,g]; rw [ass,← ass a d y,← ass x,back.symm])
      (fun b => ass x b (op d y)) l cover
  have form (n : Nat) : ∃ w, P w ∧ iter g a (n+1) = op (op a d) w := by
    induction n with
    | zero => exact ⟨y,hy,(ass a d y).symm⟩
    | succ i ih =>
      obtain ⟨w,pw,eq⟩ := ih
      refine ⟨op w (op d y),mul pw (mul hd hy),?_⟩
      rw [iter,eq]
      exact ass _ _ _
  obtain ⟨w,pw,eq⟩ := form k
  exact ⟨w,pw,hk.symm.trans eq⟩

theorem left_stable (op : M → M → M)
    (ass : ∀ x y z, op (op x y) z = op x (op y z))
    (P : M → Prop) (mul : ∀ {x y}, P x → P y → P (op x y))
    (l : List M) (fin : ∀ {x}, P x → x ∈ l)
    (c d x y : M) (hc : P c) (hd : P d) (hx : P x) (hy : P y)
    (back : c = op (op x (op d c)) y) :
    ∃ v, P v ∧ c = op v (op d c) := by
  exact right_stable (fun a b => op b a) (fun a b k => (ass k b a).symm)
    P (fun h i => mul i h) l fin c d y x hc hd hy hx (back.trans (ass _ _ _))

/-- Same return word R for *all* markings whose two boundary factors remain
    blank. The last conjunct is the fixed context that restores the path. -/
theorem sandwich (op : M → M → M)
    (ass : ∀ x y z, op (op x y) z = op x (op y z))
    (a b c h w v : M)
    (hh : h = op (op a b) c) (ha : a = op h w) (hc : c = op v h) :
    let r := op (op w b) v
    let e := op h r
    op e e = e ∧ ∀ t : M,
      let f := op (op a t) c
      let u := op f r
      op e u = u ∧ op u e = u ∧ op u h = f := by
  let r := op (op w b) v
  have hrh : op (op h r) h = h := by
    unfold r
    rw [← ass h,← ass h,← ha,ass _ v h,← hc,← hh]
  have left : op (op h r) a = a := by
    rw [ha,← ass,hrh]
  have right : op (op c r) h = c := by
    rw [hc,ass,ass,← ass h r h,hrh]
  have extend (t : M) : op (op (op (op a t) c) r) h = op (op a t) c := by
    rw [ass (op a t) c r,ass (op a t) (op c r) h,right]
  refine ⟨?_,?_⟩
  · exact (ass (op h r) h r).symm.trans (congrArg (fun z => op z r) hrh)
  · intro t
    refine ⟨?_,?_,extend t⟩
    · change op (op h r) (op (op (op a t) c) r) = _
      rw [← ass (op h r) (op (op a t) c) r,← ass (op h r) (op a t) c,
          ← ass (op h r) a t,left]
    · exact (ass _ h r).symm.trans (congrArg (fun z => op z r) (extend t))

theorem local_return (op : M → M → M)
    (ass : ∀ x y z, op (op x y) z = op x (op y z))
    (P : M → Prop) (mul : ∀ {x y}, P x → P y → P (op x y))
    (l : List M) (fin : ∀ {x}, P x → x ∈ l)
    (a b c h : M) (pa : P a) (pb : P b) (pc : P c)
    (hh : h = op (op a b) c)
    (ja : ∃ x y, P x ∧ P y ∧ a = op (op x h) y)
    (jc : ∃ x y, P x ∧ P y ∧ c = op (op x h) y) :
    ∃ r, P r ∧
     (let e := op h r
      op e e = e ∧ ∀ t : M,
        let f := op (op a t) c
        let u := op f r
        op e u = u ∧ op u e = u ∧ op u h = f) := by
  obtain ⟨x,y,px,py,eq⟩ := ja
  obtain ⟨z,k,pz,pk,eq'⟩ := jc
  obtain ⟨w,pw,hw⟩ := right_stable op ass P mul l fin a (op b c) x y pa (mul pb pc)
      px py (by rw [← ass a b c,← hh]; exact eq)
  obtain ⟨v,pv,hv⟩ := left_stable op ass P mul l fin c (op a b) z k pc (mul pa pb)
      pz pk (by rw [← hh]; exact eq')
  refine ⟨op (op w b) v,mul (mul pw pb) pv,sandwich op ass a b c h w v hh ?_ ?_⟩
  · rw [hh,ass a b c]
    exact hw
  · rw [hh]; exact hv

end Green

section Relation
variable {S : Type}

theorem recurring (E : S → S → Prop)
    (trans : ∀ {x y z}, E x y → E y z → E x z)
    (l : List S) (fin : ∀ x, x ∈ l)
    (P : S → Prop) (grow : ∀ x, P x → ∃ y, E x y ∧ P y)
    (u : S) (h : P u) : ∃ s, E u s ∧ E s s ∧ P s := by
  let f (x : {q // P q}) : {q // P q} :=
    ⟨Classical.choose (grow x.val x.property),
      (Classical.choose_spec (grow x.val x.property)).2⟩
  let g (i : Nat) := iter f ⟨u,h⟩ i
  let z (i : Nat) := (g i).val
  have step (i : Nat) : E (z i) (z (i+1)) :=
    (Classical.choose_spec (grow (g i).val (g i).property)).1
  have long (i k : Nat) : E (z i) (z (i+(k+1))) := by
    induction k with
    | zero => exact step i
    | succ k ih => exact trans ih (step (i+(k+1)))
  obtain ⟨i,k,eq⟩ := repeat_on_list l z (fun _ => fin _)
  have same : E (z i) (z i) := by
    have self := long i k
    rw [← eq] at self
    exact self
  refine ⟨z i,?_,same,(g i).property⟩
  cases i with
  | zero => exact same
  | succ n => simpa only [Nat.zero_add] using long 0 n

def comp (E F : S → S → Prop) : S → S → Prop :=
  fun x z => ∃ y, E x y ∧ F y z

/-- A path through an absorbed marked relation can be bracketed by
    two actual loop states, possibly different for each of the two runs. -/
theorem anchors (l : List S) (fin : ∀ x, x ∈ l)
    (E F : S → S → Prop) (idem : comp E E = E)
    (left : comp E F = F) (right : comp F E = F)
    (u v : S) (edge : F u v) :
    ∃ s t, E u s ∧ E s s ∧ F s t ∧ E t t ∧ E t v := by
  have trans : ∀ {a b c}, E a b → E b c → E a c := by
    intro a b c h i
    have z : comp E E a c := ⟨b,h,i⟩
    rwa [idem] at z
  have fw (x : S) (h : F x v) : ∃ y, E x y ∧ F y v := by
    rw [← left] at h
    exact h
  obtain ⟨s,us,ss,sv⟩ := recurring E trans l fin (fun a => F a v) fw u edge
  have bw (y : S) (h : F s y) : ∃ x, E x y ∧ F s x := by
    rw [← right] at h
    obtain ⟨x,i,j⟩ := h
    exact ⟨x,j,i⟩
  obtain ⟨t,tv,tt,st⟩ := recurring (fun a b => E b a)
      (fun i j => trans j i) l fin (fun b => F s b) bw v sv
  exact ⟨s,t,us,ss,st,tt,tv⟩

def run (T : Bool → S → S → Prop) : List Bool → S → S → Prop
  | [] => fun x y => x = y
  | c :: cs => comp (T c) (run T cs)

theorem hold (T : Bool → S → S → Prop) (x : S) (loops : ∀ c, T c x x) (h : List Bool) :
    run T h x x := by
  induction h with
  | nil => rfl
  | cons c cs ih => exact ⟨x,loops c,ih⟩

/-- The L,Z,R path certificate for one repeated interval. The word at the
    target is chosen by the requested bit. Other copies are completely free. -/
theorem interval (L Z R : Bool → S → S → Prop) (s t : Bool → S)
    (left : ∀ b j, L j (s b) (s b)) (right : ∀ b j, R j (t b) (t b))
    (read : ∀ b, Z b (s b) (t b)) (p q : List Bool) (b : Bool) :
    comp (run L p) (comp (Z b) (run R q)) (s b) (t b) :=
  ⟨s b,hold L (s b) (left b) p,t b,read b,hold R (t b) (right b) q⟩

end Relation
#print axioms local_return
#print axioms anchors
#print axioms interval
end LocalCut

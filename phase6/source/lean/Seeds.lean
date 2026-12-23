import Shift
import Semantic

/- Exact uniformity on distinct inputs, using only an explicit enumeration,
   XOR translation, and the stream interpolation theorem. -/
namespace Phase6B.Seeds
open Classical Phase6B.Semantic Phase6B.Shift
noncomputable section
variable {A B : Type}

def prepend {n : Nat} (a : A) (t : Fin n → A) : Fin (n+1) → A :=
  Fin.cases (motive:=fun _ => A) a t

theorem prepend_inj {n : Nat} {a b : A} {t u : Fin n → A}
    (e : prepend a t = prepend b u) : a=b ∧ t=u := by
  constructor
  · simpa [prepend] using congrFun e 0
  · funext i
    simpa [prepend] using congrFun e i.succ

def tuples (xs : List A) : (n : Nat) → List (Fin n → A)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => xs.flatMap fun a => (tuples xs n).map (prepend a)

theorem tuples_length (xs : List A) (n) : (tuples xs n).length=xs.length^n := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    rw [tuples,block_len xs _ (xs.length^n) (fun a _ => by rw [List.length_map,ih]),
        Nat.pow_succ,Nat.mul_comm]

theorem tuples_mem {xs : List A} (h : ∀ i, i∈xs) {n} (v : Fin n → A) :
    v∈tuples xs n := by
  induction n with
  | zero =>
    apply List.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [tuples]
    refine List.mem_flatMap.mpr ⟨v 0,h _,List.mem_map.mpr
      ⟨fun i => v i.succ,ih _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp [prepend]

theorem tuples_nd {xs : List A} (nd : xs.Nodup) (n) : (tuples xs n).Nodup := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    rw [tuples]
    apply block_nd _ _ nd
    · intro x _
      apply List.pairwise_map.mpr
      exact ih.imp (fun h e => h (prepend_inj e).2)
    · intro x _ y _ t hx hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,e⟩ := List.mem_map.mp hy
      exact (prepend_inj e).1.symm

def allBits (m : Nat) := tuples [false,true] m
theorem bit_len (m) : (allBits m).length=2^m := tuples_length .. 
theorem bit_mem {m} (x : Bits m) : x ∈ allBits m :=
  tuples_mem (by intro i; cases i <;> simp) x
theorem bit_nd (m) : (allBits m).Nodup := tuples_nd (by simp) _

def seeds (m d l : Nat) : List (Seed m d l) := tuples (allBits (l+d*m)) d

theorem seed_len (m d l) : (seeds m d l).length=2^((l+d*m)*d) := by
  rw [seeds,tuples_length,bit_len,Nat.pow_mul]

theorem seed_mem {m d l} (a : Seed m d l) : a ∈ seeds m d l := tuples_mem bit_mem a
theorem seed_nd (m d l) : (seeds m d l).Nodup := tuples_nd (bit_nd _) _

variable {n : Nat}
theorem assign_get {xs : List A} (nd : xs.Nodup)
    (eq : xs.length=n) (values : Fin n → B) (b : B) :
    ∃ v : A → B, ∀ i : Fin n, v (xs[i.val]'(by rw [eq]; exact i.isLt))=values i := by
  let f := fun i : Fin n => xs[i.val]'(by rw [eq]; exact i.isLt)
  have inj {i j} (e : f i = f j) : i=j := by
    have nw := List.pairwise_iff_getElem.mp nd
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · exact False.elim (nw i.val j.val (by omega) (by omega) h e)
    · exact h
    · exact False.elim (nw j.val i.val (by omega) (by omega) h e.symm)
  let v := fun x => if h : ∃ i, f i = x then values (Classical.choose h) else b
  refine ⟨v,?_⟩
  intro i
  change v (f i) = values i
  have t : ∃ j, f j = f i := ⟨i,rfl⟩
  simp only [v,dif_pos t]
  exact congrArg values (inj (Classical.choose_spec t))

/- A finite set decomposed into fibers all the same size. -/
theorem count_fibers (xs : List A) (ys : List B) (f : A → B) (n : Nat)
    (nx : xs.Nodup) (ny : ys.Nodup) (full : ∀ b, b∈ys)
    (size : ∀ b, (select xs (fun x => f x=b)).length=n) :
    ys.length*n=xs.length := by
  let part := fun b => select xs (fun x => f x=b)
  rw [← block_len ys part n (fun b _ => size b)]
  apply Nat.le_antisymm
  · have nd : (ys.flatMap part).Nodup := by
      apply block_nd _ _ ny (fun _ _ => sel_nd nx _)
      intro a _ b _ x ha hb
      exact (sel_mem.mp ha).2.symm.trans (sel_mem.mp hb).2
    apply list_bound nd
    intro x hx
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hx
    exact (sel_mem.mp h).1
  · apply list_bound nx
    intro x hx
    exact List.mem_flatMap.mpr ⟨f x,full _,sel_mem.mpr ⟨hx,rfl⟩⟩

#print axioms count_fibers
variable {m d l : Nat}

def zeroBits (l : Nat) : Bits l := fun _ => false

def zeroAt (xs : List (Bits m)) (a : Seed m d l) :=
  ∀ x∈xs, sample a x = zeroBits l

def sampleLog {xs : List (Bits m)} (h : xs.length=d) (a : Seed m d l) :
    Fin d → Bits l :=
  fun i => sample a (xs[i.val]'(by rw [h]; exact i.isLt))

theorem log_eq {xs : List (Bits m)} (h : xs.length=d) (a : Seed m d l)
    (v : Fin d → Bits l) (w : Bits m → Bits l)
    (hw : ∀ i : Fin d, w (xs[i.val]'(by rw [h]; exact i.isLt))=v i) :
    sampleLog h a=v ↔ ∀ x∈xs, sample a x = w x := by
  constructor
  · intro e x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    let i := Fin.cast h j
    exact (congrFun e i).trans (hw i).symm
  · intro e
    funext i
    rw [sampleLog,e _ (List.getElem_mem _),hw i]

theorem translate {xs : List (Bits m)} (w : Bits m → Bits l)
    (b : Seed m d l) (ok : ∀ x∈xs, sample b x = w x) :
    (select (seeds m d l) (fun a => ∀ x∈xs, sample a x=w x)).length =
    (select (seeds m d l) (zeroAt xs)).length := by
  let p := fun a : Seed m d l => ∀ x∈xs, sample a x=w x
  let t := fun a : Seed m d l => combine a b
  have inv (a : Seed m d l) : t (t a)=a := combine_cancel a b
  have inj : ∀ {a c}, t a = t c → a=c :=
    fun {a c} e => (inv a).symm.trans ((congrArg t e).trans (inv c))
  have act1 (a) (ha : p a) : zeroAt xs (t a) := by
    intro x hx
    rw [show t a = combine a b from rfl,sample_add,ha _ hx,ok x hx]
    funext i
    simp [bitSum,zeroBits]
  have act2 (a : Seed m d l) (ha : zeroAt xs a) : p (t a) := by
    intro x hx
    rw [show t a = combine a b from rfl,sample_add,ha _ hx,ok x hx]
    funext i
    simp [bitSum,zeroBits]
  let U := seeds m d l
  have un : U.Nodup := seed_nd .. 
  have sub (f g : Seed m d l → Prop) (h : ∀ a, f a → g (t a)) :
      (select U f).length ≤ (select U g).length := by
    rw [← List.length_map (f:=t)]
    apply list_bound
    · exact List.pairwise_map.mpr ((sel_nd un f).imp fun h e => h (inj e))
    · intro a ha
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      exact sel_mem.mpr ⟨seed_mem _,h _ (sel_mem.mp hr).2⟩
  exact Nat.le_antisymm (sub p _ act1) (sub _ p act2)

/- Uniformity with no independence hypothesis on samples. -/
theorem all_zero_count (xs : List (Bits m)) (nd : xs.Nodup) (h : xs.length=d) (l : Nat) :
    2^(l*d) * (select (seeds m d l) (zeroAt xs)).length = (seeds m d l).length := by
  let outputs := tuples (allBits l) d
  have sz : outputs.length = 2^(l*d) := by
    rw [tuples_length,bit_len,Nat.pow_mul]
  rw [← sz]
  apply count_fibers _ outputs (sampleLog h) _ (seed_nd ..) (tuples_nd (bit_nd _) _)
    (fun v => tuples_mem bit_mem v)
  intro v
  obtain ⟨w,hw⟩ := assign_get nd h v (zeroBits _)
  obtain ⟨b,hb⟩ := finite_interpolation xs nd h w
  have eq : (fun a : Seed m d l => sampleLog h a=v) =
      (fun a => ∀ x∈xs, sample a x=w x) := by
    funext a
    exact propext (log_eq h a v w hw)
  rw [eq]
  exact translate w b hb

#print axioms all_zero_count

end
end Phase6B.Seeds

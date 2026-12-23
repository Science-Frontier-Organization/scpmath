import Segments

/- An explicit Boolean total function. The seed, the parity check and
   all extra bits are ordinary input coordinates. Restricting them leaves
   a slice to which the actual-walk bound applies. -/
namespace Phase6B.Explicit
open Classical Phase6B.Shift Phase6B.Seeds Phase6B.Semantic Phase6B.Mix Phase6B.Eight
open Phase6B.Windows Phase6B.Segments Phase6B.Frequency
noncomputable section

inductive Port (m d l p : Nat) where
 | source (i : Fin m)
 | coeff (j : Fin d) (k : Fin (l+d*m))
 | tail (i : Fin p)
 | seal
 deriving DecidableEq

variable {Q : Type} {m d l p : Nat}

def offset (a : Seed m d l) (t : Bits p) : Bool :=
  parity (List.finRange p) t ^^
    parity (List.finRange d) (fun j => parity (List.finRange (l+d*m)) (a j))

def install (a : Seed m d l) (t : Bits p) (c : Bool) (x : Bits m) :
    Word (Port m d l p)
  | .source i => x i
  | .coeff j k => a j k
  | .tail i => t i
  | .seal => c ^^ offset a t

def coeffs (w : Word (Port m d l p)) : Seed m d l := fun j k => w (.coeff j k)
def padding (w : Word (Port m d l p)) : Bits p := fun i => w (.tail i)
def data (w : Word (Port m d l p)) : Bits m := fun i => w (.source i)
def sealBit (w : Word (Port m d l p)) := w .seal ^^ offset (coeffs w) (padding w)
def target (w : Word (Port m d l p)) := slice (coeffs w) (sealBit w) (data w)

@[simp] theorem seal_eq (a : Seed m d l) (t : Bits p) (c : Bool) (x : Bits m) :
    sealBit (install a t c x)=c := by
  change ((c ^^ offset a t) ^^ offset a t)=c
  simp [Bool.xor_assoc]

@[simp] theorem target_eq (a : Seed m d l) (t : Bits p) (c : Bool) (x : Bits m) :
    target (install a t c x) ↔ slice a c x := by rw [target,seal_eq]; exact Iff.rfl

theorem reconstruct (w : Word (Port m d l p)) :
    install (coeffs w) (padding w) (sealBit w) (data w) = w := by
  funext i
  cases i <;> simp [install,coeffs,padding,sealBit,data,Bool.xor_assoc]

/- Fixed-coordinate edges are kept only if they pass at their fixed values.
   No truth test involving a free input can be suppressed. -/
def restrict (G : Graph (Port m d l p) Q) (a : Seed m d l) (t : Bits p) (c : Bool) :
    Graph (Fin m) Q where
  start := G.start
  finish := G.finish
  edge := fun u i b v => G.edge u (.source i) b v
  free := fun u v => G.free u v ∨
    ∃ i b, (∀ x, install a t c x i=b) ∧ G.edge u i b v

variable {G : Graph (Port m d l p) Q} {a : Seed m d l} {t : Bits p} {c : Bool}
  {x : Bits m} {u v : Q}

theorem lift {s : Word (Fin m)} (w : Walk (restrict G a t c) x u s v) :
    ∃ z, Walk G (install a t c x) u z v := by
  induction w with
  | stop p => exact ⟨_,.stop _⟩
  | free e _ ih =>
    obtain ⟨z,h⟩ := ih
    rcases e with q|⟨i,b,eq,f⟩
    · exact ⟨_,.free q h⟩
    · rw [← eq x] at f
      exact ⟨_,.test f h⟩
  | @test u v w s i e _ ih =>
    obtain ⟨z,h⟩ := ih
    exact ⟨_,Walk.test (G:=G) (x:=install a t c x) (i:=Port.source i) e h⟩

theorem restrict_sound (re : Reliable G target) (a : Seed m d l)
    (t : Bits p) (c : Bool) : Reliable (restrict G a t c) (slice a c) := by
  intro x s w
  obtain ⟨z,h⟩ := lift w
  exact (target_eq _ _ _ _).mp (re _ _ h)

def plain : Port m d l p → Option (Fin m)
 | .source i => some i
 | _ => none

theorem project {ls : List (Port m d l p)}
    (w : Reads G (install a t c x) u ls v) :
    Reads (restrict G a t c) x u (ls.filterMap plain) v := by
  induction w with
  | stop p => exact .stop _
  | free e _ ih => exact .free (.inl e) ih
  | @test u v w s i e _ ih =>
    cases i with
    | source i => exact .test (i:=i) e ih
    | coeff j k => exact .free (.inr ⟨.coeff j k,_,fun _ => rfl,e⟩) ih
    | tail i => exact .free (.inr ⟨.tail i,_,fun _ => rfl,e⟩) ih
    | «seal» => exact .free (.inr ⟨.seal,_,fun _ => rfl,e⟩) ih

def OnceData (G : Graph (Port m d l p) Q) (w : Word (Port m d l p)) :=
  ∃ ls, Reads G w G.start ls G.finish ∧ (ls.filterMap plain).Nodup

theorem from_full {w : Word (Port m d l p)} (h : NoRepeat G w) : OnceData G w := by
  obtain ⟨ls,h,nd⟩ := h
  refine ⟨ls,h,?_⟩
  clear h
  induction ls with
  | nil => simp
  | cons i tail ih =>
    obtain ⟨out,ok⟩ := List.nodup_cons.mp nd
    have tnd := ih ok
    cases i with
    | source i =>
      apply List.nodup_cons.mpr
      refine ⟨?_,tnd⟩
      intro mem
      obtain ⟨z,hz,e⟩ := List.mem_filterMap.mp mem
      cases z <;> simp [plain] at e
      subst i
      contradiction
    | _ => exact tnd

theorem restrict_good (h : OnceData G (install a t c x)) :
    NoRepeat (restrict G a t c) x := by
  obtain ⟨ls,w,nd⟩ := h
  exact ⟨_,project w,nd⟩

#print axioms restrict_sound
#print axioms restrict_good
#print axioms from_full
abbrev Instance (m d l p : Nat) := Word (Port m d l p)
def check (x : Bits m) := parity (List.finRange m) x

def legalSeeds (d l : Nat) (x : Bits m) :=
  select (seeds m d l) (fun a => raw a x)

def positives (m d l p : Nat) : List (Instance m d l p) :=
  (allBits m).flatMap fun x =>
    (legalSeeds d l x).flatMap fun a =>
      (allBits p).map fun t => install a t (check x) x

theorem positive_iff (w : Instance m d l p) :
    w∈positives m d l p ↔ target w := by
  constructor
  · intro h
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,hat⟩ := List.mem_flatMap.mp hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hat
    exact (target_eq ..).mpr ⟨(sel_mem.mp ha).2,rfl⟩
  · intro h
    have e : check (data w)=sealBit w := h.2
    refine List.mem_flatMap.mpr ⟨data w,bit_mem _,List.mem_flatMap.mpr ⟨coeffs w,
      sel_mem.mpr ⟨seed_mem _,h.1⟩,List.mem_map.mpr ⟨padding w, bit_mem _,?_⟩⟩⟩
    rw [e,reconstruct]

theorem positive_nd (m d l p : Nat) : (positives m d l p).Nodup := by
  apply block_nd _ _ (bit_nd _)
  · intro x _
    apply block_nd _ _ (sel_nd (seed_nd ..) _)
    · intro a _
      apply List.pairwise_map.mpr
      apply (bit_nd p).imp
      intro u v h e
      exact h (congrArg padding e)
    · intro a _ b _ w ha hb
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨u,_,e⟩ := List.mem_map.mp hb
      exact congrArg coeffs e.symm
  · intro x _ y _ w hx hy
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hx
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hy
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨u,_,e⟩ := List.mem_map.mp hb
    exact congrArg data e.symm

theorem positive_count (hd : 0 < d) (m l p : Nat) :
    2^l*(positives m d l p).length = (seeds m d l).length * 2^p * 2^m := by
  let k := (legalSeeds d l (zeroBits m)).length
  have exact_count : 2^l*k=(seeds m d l).length := single_count hd (zeroBits m) _
  have fixed (x : Bits m) : (legalSeeds d l x).length = k :=
    Nat.mul_left_cancel (Nat.two_pow_pos _) ((single_count hd x l).trans exact_count.symm)
  rw [positives,block_len _ _ (k*2^p),bit_len,← exact_count]
  · ac_rfl
  · intro x _
    rw [block_len _ _ (2^p) (fun _ _ => by rw [List.length_map,bit_len]),fixed]

abbrev Code (m d l p : Nat) := Seed m d l × Bits p × Bool
def code (w : Instance m d l p) : Code m d l p := (coeffs w,padding w,sealBit w)
def restore (z : Code m d l p) (x : Bits m) := install z.1 z.2.1 z.2.2 x

theorem class_len (xs : List (Instance m d l p)) (nd : xs.Nodup)
    (ds : List (Seed m d l)) (sub : ∀ w∈xs, coeffs w∈ds)
    (k : Nat) (cap : ∀ z : Code m d l p, z.1∈ds →
      ∃ ys : List (Bits m), ys.length ≤ k ∧ ∀ w∈xs, code w=z → data w∈ys) :
    xs.length ≤ ds.length * (2^p*2) * k := by
  let indices := cross ds (cross (allBits p) [false,true])
  have length : indices.length=ds.length*(2^p*2) := by
    simp [indices,cross_length,bit_len]
  rw [← length]
  apply cover_len xs indices (fun z w => code w = z)
  · intro w hw
    have h : sealBit w ∈ [false,true] := by cases sealBit w <;> simp
    exact ⟨code w,cross_mem (sub w hw) (cross_mem (bit_mem _) h),rfl⟩
  · intro z hz
    have hz1 : z.1 ∈ ds := by
      obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hz
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact ha
    obtain ⟨ys,small,all⟩ := cap z hz1
    have e : (ys.map (restore z)).length ≤ k := by rwa [List.length_map]
    apply Nat.le_trans _ e
    apply list_bound (sel_nd nd _)
    intro w hw
    obtain ⟨first,last⟩ := sel_mem.mp hw
    refine List.mem_map.mpr ⟨_,all w first last,?_⟩
    rw [←last]
    exact reconstruct _

#print axioms positive_count
#print axioms positive_nd
#print axioms positive_iff

theorem finite_bound {b r : Nat} (big : 100 ≤ b) (hr : r ≤ 2^(Volume.gap*b))
    (len : m=Volume.block*b)
    (G : Graph (Port m (r*r) l p) Q) (re : Reliable G target)
    (states : List Q) (pool : ∀ q, q∈states)
    (xs : List (Instance m (r*r) l p)) (nd : xs.Nodup)
    (yes : ∀ x∈xs, OnceData G x) :
    xs.length ≤ (badSeeds m r l).length * (2^p*2) * 2^m +
      (seeds m (r*r) l).length * (2^p*2) * (states.length^7 * 2^(m-b+4)) := by
  let bad := fun w : Instance m (r*r) l p => coeffs w ∈ badSeeds m r l
  rw [← split_len xs bad]
  apply Nat.add_le_add
  · apply class_len _ (sel_nd nd _) _ (fun _ h => (sel_mem.mp h).2)
    intro z _
    exact ⟨allBits m,Nat.le_of_eq (bit_len _),fun _ _ _ => bit_mem _⟩
  · apply class_len _ (sel_nd nd _) _ (fun _ _ => seed_mem _)
    intro z _
    by_cases exception : z.1∈badSeeds m r l
    · refine ⟨[],Nat.zero_le _,?_⟩
      intro w hw hz
      rw [←hz] at exception
      exact False.elim ((sel_mem.mp hw).2 exception)
    · let B := restrict G z.1 z.2.1 z.2.2
      refine ⟨select (allBits m) (NoRepeat B), explicit_slice big hr len _ _ exception B
        (restrict_sound re _ _ _) states pool,?_⟩
      intro w hw hz
      apply sel_mem.mpr
      refine ⟨bit_mem _,?_⟩
      unfold B
      rw [←hz]
      apply restrict_good
      change OnceData G (install (coeffs w) (padding w) (sealBit w) (data w))
      rw [reconstruct]
      exact yes w (sel_mem.mp hw).1

#print axioms finite_bound

end
end Phase6B.Explicit

import Windows
import Rates

/- Any actual read-once accepting walk of a sound program for a sensitive
   function can be partitioned into the eight pieces. Free edges have no cost. -/
namespace Phase6B.Segments
open Classical Phase6B.Semantic Phase6B.Triangle Phase6B.Frequency Phase6B.Mix
open Phase6B.Signature Phase6B.Eight Phase6B.Seeds Phase6B.Windows
noncomputable section

variable {I Q : Type}

inductive Reads (G : Graph I Q) (x : Word I) : Q → List I → Q → Prop
 | stop (p) : Reads G x p [] p
 | free {p q r u} : G.free p q → Reads G x q u r → Reads G x p u r
 | test {p q r u i} : G.edge p i (x i) q → Reads G x q u r → Reads G x p (i::u) r

variable {G : Graph I Q} {x : Word I} {p q : Q} {u : List I}

def NoRepeat (G : Graph I Q) (x : Word I) :=
  ∃ u, Reads G x G.start u G.finish ∧ u.Nodup

def mask (u : List I) : Word I := fun i => decide (i∈u)

theorem to_walk (w : Reads G x p u q) : Walk G x p (mask u) q := by
  induction w with
  | stop p =>
    rw [show mask ([] : List I) = (fun _ => false) by funext i; simp [mask]]
    exact .stop _
  | free e _ ih => exact .free e ih
  | @test p q r u i e _ ih =>
    have eq : mask (i::u) = fun j => decide (j=i) || mask u j := by
      funext j
      simp [mask]
    rw [eq]
    exact .test e ih

theorem covers {F : Word I → Prop} (se : Sensitive F) (re : Reliable G F)
    (w : Reads G x G.start u G.finish) (i : I) : i∈u := by
  apply Classical.byContradiction
  intro ne
  let y := fun j => if j=i then !x j else x j
  have a := to_walk w
  have z : Walk G y G.start (mask u) G.finish := by
    apply exchange a
    intro j h
    have ji : j≠i := by
      rintro rfl
      exact ne (of_decide_eq_true h)
    simp [y,ji]
  have eq := se x y (re _ _ a) (re _ _ z) i (by intro j h; simp [y,h])
  simp [y] at eq

theorem chop (w : Reads G x p u q) {a b : List I} (h : u = a ++ b) :
    ∃ v, Reads G x p a v ∧ Reads G x v b q := by
  induction w generalizing a b with
  | stop p =>
    have e := List.append_eq_nil_iff.mp h.symm
    rw [e.1,e.2]
    exact ⟨_,.stop _,.stop _⟩
  | free e _ ih =>
    obtain ⟨v,u,t⟩ := ih h
    exact ⟨v,.free e u,t⟩
  | @test p q r u i e v ih =>
    cases a with
    | nil =>
      simp at h
      subst b
      exact ⟨_,.stop _,.test e v⟩
    | cons j a =>
      obtain ⟨rfl,a0⟩ := List.cons.inj h
      obtain ⟨c,u',v'⟩ := ih a0
      exact ⟨c,.test e u',v'⟩

theorem divide {n : Nat} (cap : Fin (n+1) → Nat) (w : Reads G x p u q)
    (h : u.length = (List.ofFn cap).sum) :
    ∃ (s : Fin (n+2) → Q) (a : Fin (n+1) → List I),
      s 0 = p ∧ s (Fin.last (n+1)) = q ∧ (List.ofFn a).flatten = u ∧
      ∀ i, (a i).length=cap i ∧ Reads G x (s i.castSucc) (a i) (s i.succ) := by
  induction n generalizing p u with
  | zero =>
    refine ⟨prepend p (fun _ => q),fun _ => u,rfl,rfl,?_,?_⟩
    · simp [List.ofFn_succ]
    · intro i
      have eq : i=0 := Fin.ext (by omega)
      subst i
      exact ⟨by simpa [List.ofFn_succ] using h,w⟩
  | succ n ih =>
    rw [List.ofFn_succ,List.sum_cons] at h
    obtain ⟨v,left,right⟩ := chop w (List.take_append_drop (cap 0) u).symm
    obtain ⟨s,a,h0,hf,hh,he⟩ := ih (fun i => cap i.succ) right
      (by rw [List.length_drop]; omega)
    refine ⟨prepend p s,prepend (u.take (cap 0)) a,rfl,hf,?_,?_⟩
    · rw [List.ofFn_succ]
      simp only [prepend,Fin.cases_zero,Fin.cases_succ,List.flatten_cons,hh,
        List.take_append_drop]
    · intro i
      cases i using Fin.cases with
      | zero =>
        refine ⟨List.length_take_of_le (by omega),?_⟩
        change Reads G x p _ (s 0)
        rwa [h0]
      | succ i => exact he i

#print axioms covers
#print axioms divide
variable {n : Nat} {a : Fin n → List I}

theorem disjoint_pieces (nd : (List.ofFn a).flatten.Nodup) {i j : Fin n}
    (lt : i.val<j.val) {v : I} (hi : v∈a i) (hj : v∈a j) : False := by
  have e := (List.pairwise_flatten.mp nd).2
  have si : i.val < (List.ofFn a).length := by simp
  have sj : j.val < (List.ofFn a).length := by simp
  have h := List.pairwise_iff_getElem.mp e _ _ si sj lt
  rw [List.getElem_ofFn,List.getElem_ofFn] at h
  exact h v hi v hj rfl

theorem unique_piece (nd : (List.ofFn a).flatten.Nodup) {i j : Fin n}
    {v : I} (hi : v∈a i) (hj : v∈a j) : i=j := by
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with h|h|h
  · exact False.elim (disjoint_pieces nd h hi hj)
  · exact h
  · exact False.elim (disjoint_pieces nd h hj hi)

def cap (z : Rates) (i : Part) := if i.val % 2 = 0 then z.g else z.q-z.g

theorem cap_total (z : Rates) (h : z.g≤z.q) :
    (List.ofFn (cap z)).sum = 4*z.q := by
  simp only [List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil]
  change z.g + (z.q-z.g + (z.g + (z.q-z.g + (z.g + (z.q-z.g + (z.g +
    (z.q-z.g + 0))))))) = 4*z.q
  omega

def kept (a : Part → List I) (t : Cut) := fun i => if t i then a i else []

theorem used (z : Rates) (a : Part → List I) (len : ∀ i, (a i).length=cap z i)
    (t : Cut) :
    (List.ofFn (kept a t)).flatten.length = cost z t := by
  have k (i : Part) : (kept a t i).length=if t i then cap z i else 0 := by
    cases h : t i <;> simp [kept,h,len]
  rw [List.length_flatten]
  simp only [List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil,List.map_cons,
      List.map_nil,k,cost,Nat.add_zero,Nat.add_assoc]
  rfl

theorem schedule {F : Word I → Prop} {ls : List I} {z : Rates}
    (ns : ls.Nodup) (full : ∀ i, i∈ls) (len : ls.length=4*z.q) (sz : z.g≤z.q)
    (se : Sensitive F) (re : Reliable G F) (nr : NoRepeat G x) :
    Scheduled G ls z x := by
  obtain ⟨l,w,nd⟩ := nr
  have all := covers se re w
  have eq : l.length = ls.length := Nat.le_antisymm
    (list_bound nd (fun {_} _ => full _)) (list_bound ns (fun {_} _ => all _))
  obtain ⟨s,a,hi,hf,ha,he⟩ := divide (n:=7) (cap z) w
    (by rw [eq,len,cap_total z sz])
  have nflat : (List.ofFn a).flatten.Nodup := ha.symm ▸ nd
  have piece (j : I) : ∃ i, j∈a i := by
    have h : j∈(List.ofFn a).flatten := by rw [ha]; exact all _
    obtain ⟨_,p,q⟩ := List.mem_flatten.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp p
    exact ⟨i,q⟩
  let paint : Paint I := fun j => Classical.choose (piece j)
  have own (j) : j∈a (paint j) := Classical.choose_spec (piece j)
  refine ⟨s,paint,hi,hf,?_,?_⟩
  · intro i
    have eq0 : (fun j => decide (paint j=i)) = mask (a i) := by
      funext j
      apply Bool.eq_iff_iff.mpr
      simp only [mask,decide_eq_true_eq]
      exact ⟨fun h => h ▸ own j,fun h => unique_piece nflat (own j) h⟩
    rw [eq0]
    exact to_walk (he i).2
  · intro t
    rw [← used z a (fun i => (he i).1)]
    apply list_bound (sel_nd ns _)
    intro j hj
    have p : t (paint j)=true := (sel_mem.mp hj).2
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨paint j,rfl⟩,by
      simp only [kept,p,ite_true]; exact own j⟩

#print axioms schedule

theorem no_repeat_bound [DecidableEq I] {F : Word I → Prop} {ls : List I}
    {b r : Nat} (big : 100 ≤ b) (hr : r ≤ 2^(Volume.gap*b))
    (ns : ls.Nodup) (full : ∀ i, i∈ls) (len : ls.length=Volume.block*b)
    (se : Sensitive F) (rf : RectFree F r) (re : Reliable G F)
    (states : List Q) (pool : ∀ q, q∈states)
    (xs : List (Word I)) (nx : xs.Nodup) (each : ∀ x∈xs, NoRepeat G x) :
    xs.length ≤ states.length^7 * 2^(Volume.block*b-b+4) := by
  let z := Rates.rates b r
  have cond : Arithmetic z ls.length := by rw [len]; exact Rates.valid big hr
  have sz : z.g ≤ z.q := by simp only [z,Rates.rates,Volume.gap]; omega
  have half : 2*z.q-z.g ≤ z.h := by simp only [z,Rates.rates,Volume.gap]; omega
  have ln : ls.length=4*z.q := by simp only [len,z,Rates.rates,Volume.block]; omega
  have sched : ∀ x∈xs, Scheduled G ls z x :=
    fun x hx => schedule ns full ln sz se re (each x hx)
  exact Nat.le_trans (scheduled_bound ns full nx se rf cond sz half re states pool sched)
    (Nat.mul_le_mul_left _ Rates.final_rate)

theorem explicit_slice {m b r l : Nat} (big : 100 ≤ b) (hr : r ≤ 2^(Volume.gap*b))
    (len : m=Volume.block*b) (a : Shift.Seed m (r*r) l) (c : Bool)
    (good : a∉badSeeds m r l) (G : Graph (Fin m) Q) (re : Reliable G (slice a c))
    (states : List Q) (pool : ∀ q, q∈states) :
    (select (allBits m) (NoRepeat G)).length ≤ states.length^7 * 2^(m-b+4) := by
  subst m
  exact no_repeat_bound big hr (coord_nd _) coord_mem List.length_finRange
    (sense a c) (Windows.free a c good) re states pool _
    (sel_nd (bit_nd _) _) (fun _ h => (sel_mem.mp h).2)

#print axioms no_repeat_bound
#print axioms explicit_slice

end
end Phase6B.Segments

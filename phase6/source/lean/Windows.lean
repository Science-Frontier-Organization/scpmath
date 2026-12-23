import Seeds
import Eight

/- Every grid in Mix has an injective Cartesian list of points.
   Count the coefficients yielding an all-zero output on any such grid. -/
namespace Phase6B.Windows
open Classical Phase6B.Shift Phase6B.Seeds Phase6B.Semantic Phase6B.Mix Phase6B.Eight
noncomputable section
variable {m d l r : Nat} {A B : Type}

def cross (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap fun a => ys.map (a,·)

theorem cross_length (xs : List A) (ys : List B) :
    (cross xs ys).length = xs.length*ys.length := by
  exact block_len xs _ ys.length (fun _ _ => List.length_map _)

theorem cross_mem {xs : List A} {ys : List B} {a : A} {b : B} (ha : a∈xs) (hb : b∈ys) :
    (a,b)∈cross xs ys :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

abbrev Grid (m : Nat) := Bits m × List (Bits m) × List (Bits m)
def grids (m r : Nat) : List (Grid m) :=
  let items := logs (allBits m) r
  cross (allBits m) (cross items items)

def points (g : Grid m) : List (Bits m) :=
  g.2.1.flatMap fun y => g.2.2.map fun z => patch g.1 y z

theorem grid_count (m r : Nat) : (grids m r).length = 2^(m+(m*r+m*r)) := by
  simp only [grids,cross_length,logs_len,bit_len,Nat.pow_add,Nat.pow_mul]

theorem point_inj (u y z y' z' : Bits m)
    (hy : bits u y=y) (hz : bits (inv u) z=z)
    (hy' : bits u y'=y') (hz' : bits (inv u) z'=z')
    (e : patch u y z = patch u y' z') : y=y' ∧ z=z' := by
  have a : ∀ t v : Bits m, bits u (patch u t v)=bits u t := by
    intro t v
    funext i
    cases h : u i <;> simp [bits,patch,h]
  have b : ∀ t v : Bits m, bits (inv u) (patch u t v)=bits (inv u) v := by
    intro t v
    funext i
    cases h : u i <;> simp [bits,patch,inv,h]
  exact ⟨by rw [← hy,←hy',← a y z,e,a],by rw [←hz,←hz',← b y z,e,b]⟩

theorem points_nd (u : Bits m) (ys zs : List (Bits m))
    (ny : ys.Nodup) (nz : zs.Nodup) (py : Projected u ys) (pz : Projected (inv u) zs) :
    (points (u,ys,zs)).Nodup := by
  apply block_nd _ _ ny
  · intro y hy
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj h e
    apply List.pairwise_iff_getElem.mp nz i j hi hj h
    exact (point_inj u _ _ _ _ (py y hy) (pz _ (List.getElem_mem hi))
      (py y hy) (pz _ (List.getElem_mem hj)) e).2
  · intro y hy y' hy' a ha ha'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨z',hz',e⟩ := List.mem_map.mp ha'
    exact (point_inj u _ _ _ _ (py y hy) (pz _ hz) (py y' hy') (pz _ hz') e.symm).1

def raw (a : Seed m d l) (x : Bits m) := sample a x = zeroBits l

def marked (g : Grid m) (a : Seed m d l) :=
  (points g).Nodup ∧ (points g).length=d ∧ zeroAt (points g) a

theorem catch_grid (a : Seed m (r*r) l) (h : ¬RectFree (raw a) r) :
    ∃ g∈grids m r, marked g a := by
  apply Classical.byContradiction
  intro hh
  apply h
  intro u ys zs ny nz py pz hit
  by_cases hy : ys.length<r
  · exact .inl hy
  by_cases hz : zs.length<r
  · exact .inr hz
  have ey := List.length_take_of_le (Nat.le_of_not_gt hy)
  have ez := List.length_take_of_le (Nat.le_of_not_gt hz)
  let g : Grid m := (u,ys.take r,zs.take r)
  have suby := (List.take_sublist r ys).subset
  have subz := (List.take_sublist r zs).subset
  apply False.elim
  apply hh
  refine ⟨g,cross_mem (bit_mem u) (cross_mem (logs_mem _ bit_mem _ _ ey)
      (logs_mem _ bit_mem _ _ ez)),?_,?_,?_⟩
  · exact points_nd _ _ _ (ny.sublist (List.take_sublist ..))
      (nz.sublist (List.take_sublist ..)) (fun y k => py y (suby k))
      (fun z k => pz z (subz k))
  · change ((ys.take r).flatMap (fun y => (zs.take r).map (fun z => patch u y z))).length = _
    rw [block_len _ _ r (fun _ _ => by rw [List.length_map,ez]),ey]
  · intro x hx
    obtain ⟨y,h1,h2⟩ := List.mem_flatMap.mp hx
    obtain ⟨z,h3,rfl⟩ := List.mem_map.mp h2
    exact hit y (suby h1) z (subz h3)

def badSeeds (m r l : Nat) : List (Seed m (r*r) l) :=
  select (seeds m (r*r) l) fun a => ¬RectFree (raw a) r

theorem grid_union (m r l : Nat) :
    (badSeeds m r l).length*2^(l*(r*r)) ≤
    2^(m+(m*r+m*r))*(seeds m (r*r) l).length := by
  let tot := (seeds m (r*r) l).length
  let denom := 2^(l*(r*r))
  have ho : 0 < denom := Nat.pow_pos (by decide)
  have cap (g : Grid m) (_ : g ∈ grids m r) :
      (select (badSeeds m r l) (marked g)).length ≤ tot/denom := by
    apply (Nat.le_div_iff_mul_le ho).mpr
    by_cases ok : (points g).Nodup ∧ (points g).length = r*r
    · have sub : (select (badSeeds m r l) (marked g)).length ≤
          (select (seeds m (r*r) l) (zeroAt (points g))).length := by
        apply list_bound (sel_nd (sel_nd (seed_nd ..) _) _)
        intro a ha
        obtain ⟨inB,_,_,yes⟩ := sel_mem.mp ha
        exact sel_mem.mpr ⟨(sel_mem.mp inB).1,yes⟩
      rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left denom sub)
        (Nat.le_of_eq (all_zero_count _ ok.1 ok.2 l))
    · have empty : select (badSeeds m r l) (marked g) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        obtain ⟨_,p,q,_⟩ := sel_mem.mp ha
        exact ok ⟨p,q⟩
      simp [empty]
  have bound := cover_len (badSeeds m r l) (grids m r) marked (tot/denom)
    (fun a ha => catch_grid a (sel_mem.mp ha).2) cap
  rw [← grid_count]
  exact Nat.le_trans (Nat.mul_le_mul_right denom bound) (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self tot denom))

#print axioms grid_union
theorem blank_horner (n : Nat) (x : Bits m) :
    horner x (List.ofFn (fun _ : Fin n => nilS)) = nilS := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,horner,ih,act_nil,zero_add]

theorem const_seed (hd : 0 < d) (v : Bits l) :
    ∃ b : Seed m d l, ∀ x, sample b x = v := by
  cases d with
  | zero => omega
  | succ d =>
    let N := l+(d+1)*m
    let b : Seed m (d+1) l := prepend (cut N (pad v)) (fun _ => zeroBits N)
    have z : pad (zeroBits N) = nilS := by
      funext j
      simp [pad,nilS,zeroBits]
    have e : table b = pad (cut N (pad v)) :: List.ofFn (fun _ : Fin d => nilS) := by
      rw [table,List.ofFn_succ]
      simp only [b,prepend,Fin.cases_zero,Fin.cases_succ,z]
    refine ⟨b,?_⟩
    intro x
    rw [sample,e,horner,blank_horner,act_nil,add_zero]
    funext i
    have hi : i.val < N := by unfold N; omega
    simp [cut,pad,hi]

theorem single_count (hd : 0 < d) (x : Bits m) (l : Nat) :
    2^l * (select (seeds m d l) (fun a => raw a x)).length = (seeds m d l).length := by
  rw [← bit_len l]
  apply count_fibers _ (allBits l) (fun a => sample a x) _ (seed_nd ..)
    (bit_nd l) bit_mem
  intro v
  obtain ⟨b,hb⟩ := const_seed (m:=m) hd v
  have eq := translate (xs:=[x]) (fun _ => v) b (fun z _ => hb z)
  have zp : (zeroAt [x] : Seed m d l → Prop) = fun a => raw a x := by
    funext a
    simp [zeroAt,raw]
  rw [zp] at eq
  simpa using eq

def parity (ls : List A) (x : A → Bool) : Bool :=
  ls.foldr (fun i b => x i ^^ b) false

theorem parity_agree (ls : List A) (x y : A → Bool)
    (same : ∀ i∈ls, x i=y i) : parity ls x = parity ls y := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    change (x a ^^ parity ls x) = (y a ^^ parity ls y)
    rw [same a List.mem_cons_self,ih (fun i h => same i (List.mem_cons_of_mem _ h))]

theorem parity_sensitive (ls : List A) (nd : ls.Nodup) (j : A) (hj : j∈ls)
    (x y : A → Bool) (same : ∀ i, i≠j → x i=y i)
    (e : parity ls x = parity ls y) : x j=y j := by
  induction ls with
  | nil => simp at hj
  | cons a ls ih =>
    change (x a ^^ parity ls x) = (y a ^^ parity ls y) at e
    obtain ⟨ne,nl⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hj with k|k
    · subst a
      have h := parity_agree ls x y (fun i hi => same i (by rintro rfl; contradiction))
      rw [h] at e
      cases z : parity ls y <;> simpa [z] using e
    · have neq : a≠j := fun eq => ne (eq ▸ k)
      rw [same a neq] at e
      apply ih nl k
      cases z : y a <;> simpa [z] using e

theorem coord_nd (m : Nat) : (List.finRange m).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h e
  rw [List.getElem_finRange,List.getElem_finRange] at e
  have := congrArg Fin.val e
  exact (Nat.ne_of_lt h) this

theorem coord_mem {m} (i : Fin m) : i ∈ List.finRange m := by
  have h : i.val < (List.finRange m).length := by simp
  have e : (List.finRange m)[i.val]'h = i := by
    rw [List.getElem_finRange]
    rfl
  exact e ▸ List.getElem_mem h

def slice (a : Seed m d l) (b : Bool) (x : Bits m) :=
  raw a x ∧ parity (List.finRange m) x=b

theorem sense (a : Seed m d l) (b : Bool) : Sensitive (slice a b) := by
  intro x y hx hy i h
  exact parity_sensitive _ (coord_nd m) i (coord_mem i) x y h (hx.2.trans hy.2.symm)

theorem free (a : Seed m (r*r) l) (b : Bool) (h : a∉badSeeds m r l) :
    RectFree (slice a b) r := by
  have f : RectFree (raw a) r :=
    Classical.byContradiction fun e => h (sel_mem.mpr ⟨seed_mem a,e⟩)
  intro u ys zs ny nz py pz hz
  exact f u ys zs ny nz py pz (fun y hy z k => (hz y hy z k).1)

#print axioms sense
#print axioms single_count
#print axioms free

end
end Phase6B.Windows

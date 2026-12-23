import Boolean

/- Every ordinary input bit belongs to the coordinate list once.
   A positive word has no positive Hamming neighbor. -/
namespace Phase6B.Ports
open Classical Phase6B.Windows Phase6B.Explicit Phase6B.Boolean
open Phase6B.Semantic Phase6B.Mix Phase6B.Eight Phase6B.Frequency
open Phase6B.Seeds Phase6B.Shift Phase6B.Segments
noncomputable section
variable {m d l p : Nat}

def rows (m d l p : Nat) : List (Port m d l p) :=
  (List.finRange d).flatMap fun j => (List.finRange (l+d*m)).map (Port.coeff j)

def coords (m d l p : Nat) : List (Port m d l p) :=
  .seal :: ((List.finRange m).map Port.source ++
      ((List.finRange p).map Port.tail ++ rows m d l p))

theorem len_rows (m d l p) : (rows m d l p).length = d*(l+d*m) := by
  rw [rows,block_len _ _ (l+d*m) (fun _ _ => by rw [List.length_map,List.length_finRange]),
      List.length_finRange]

theorem total_bits (u p) :
    (coords (width u) degreeN (4*u) p).length=lengthN u p := by
  simp only [coords,List.length_cons,List.length_append,List.length_map,List.length_finRange,
    len_rows,lengthN]
  omega

theorem rows_mem (i : Port m d l p) :
    i∈rows m d l p ↔ ∃ j k, i = .coeff j k := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    exact ⟨j,k,rfl⟩
  · rintro ⟨j,k,rfl⟩
    exact List.mem_flatMap.mpr ⟨j,coord_mem _,List.mem_map.mpr ⟨k,coord_mem _,rfl⟩⟩

theorem full (i : Port m d l p) : i∈coords m d l p := by
  cases i <;> simp [coords,rows_mem,coord_mem]

theorem rows_nd (m d l p : Nat) : (rows m d l p).Nodup := by
  apply block_nd _ _ (coord_nd _)
  · intro j _
    apply List.pairwise_map.mpr
    exact (coord_nd _).imp fun h e => h (Port.coeff.inj e).2
  · intro i _ j _ a ha hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,e⟩ := List.mem_map.mp hb
    exact (Port.coeff.inj e).1.symm

theorem distinct (m d l p : Nat) : (coords m d l p).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨by simp [rows_mem],List.pairwise_append.mpr ⟨?_,?_,?_⟩⟩
  · apply List.pairwise_map.mpr
    exact (coord_nd _).imp fun h e => h (Port.source.inj e)
  · apply List.pairwise_append.mpr
    refine ⟨?_,rows_nd ..,?_⟩
    · apply List.pairwise_map.mpr
      exact (coord_nd _).imp fun h e => h (Port.tail.inj e)
    · intro i hi j hj e
      subst j
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
      simp [rows_mem] at hj
  · intro i hi j hj e
    subst j
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    simp [rows_mem] at hj

variable {A B : Type}

theorem parity_append (xs ys : List A) (f : A → Bool) :
    parity (xs++ys) f = (parity xs f ^^ parity ys f) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih =>
    change (f x ^^ parity (xs++ys) f) = ((f x ^^ parity xs f) ^^ parity ys f)
    rw [ih,Bool.xor_assoc]

theorem parity_map (xs : List A) (g : A → B) (f : B → Bool) :
    parity (xs.map g) f = parity xs (fun a => f (g a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f (g x) ^^ parity (xs.map g) f) = (f (g x) ^^ parity xs (fun a => f (g a)))
    rw [ih]

theorem parity_flat (xs : List A) (g : A → List B) (f : B → Bool) :
    parity (xs.flatMap g) f = parity xs (fun a => parity (g a) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,parity_append,ih]
    rfl

theorem total_parity (w : Instance m d l p) (h : target w) :
    parity (coords m d l p) w = false := by
  have e : parity (rows m d l p) w =
      parity (List.finRange d) (fun j => parity (List.finRange (l+d*m)) (coeffs w j)) := by
    rw [rows,parity_flat]
    congr 1
    funext j
    rw [parity_map]
    rfl
  unfold coords
  change (w .seal ^^ parity _ w) = false
  rw [parity_append,parity_append,e,parity_map,parity_map]
  change (w .seal ^^ (parity (List.finRange m) (data w) ^^ offset (coeffs w) (padding w))) = false
  rw [h.2,sealBit]
  simp [Bool.xor_assoc]

theorem sensitive : Sensitive (target (m:=m) (d:=d) (l:=l) (p:=p)) := by
  intro x y hx hy j a
  exact parity_sensitive _ (distinct ..) j (full _) x y a
    ((total_parity _ hx).trans (total_parity _ hy).symm)

#print axioms total_bits
#print axioms full
#print axioms distinct
#print axioms sensitive
theorem progression (u p : Nat) : lengthN u p = step*u+1+p := by
  unfold lengthN step width
  rw [Nat.add_mul,Nat.mul_assoc degreeN,Nat.add_mul,Nat.mul_assoc degreeN,
      Nat.mul_assoc Volume.block]

theorem step_pos : 0 < step := by
  unfold step
  exact Nat.add_pos_right _ (by decide)

theorem choose_size {N : Nat} (h : 2*step+1≤N) :
    ∃ u p, 2≤u ∧ p<step ∧ lengthN u p=N ∧ N/step≤4*u := by
  let u := (N-1)/step
  let p := (N-1)%step
  have hu : 2 ≤ u := (Nat.le_div_iff_mul_le step_pos).mpr (by omega)
  have hp : p < step := Nat.mod_lt _ step_pos
  have id : step*u + p = N-1 := Nat.div_add_mod (N-1) step
  have jump : N < (u+2)*step := by
    rw [Nat.mul_comm,Nat.mul_add,Nat.mul_two]
    have := step_pos
    omega
  have e := (Nat.div_lt_iff_lt_mul step_pos).mpr jump
  exact ⟨u,p,hu,hp,by rw [progression]; omega,by omega⟩

def domain (u p : Nat) : List (Word (Inputs u p)) :=
   positives (width u) degreeN (4*u) p

theorem inhabited (u p : Nat) : 0 < (domain u p).length := by
  have pos : 0 < 2^(4*u)*(domain u p).length := by
    rw [domain,positive_count (d:=degreeN) (by decide),seed_len]
    exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
      (Nat.two_pow_pos _)
  exact Nat.pos_of_mul_pos_left pos

theorem unscheduled {N u p : Nat} {Q : Type} (hu : 2≤u) (rate : N/step≤4*u)
    (G : Graph (Inputs u p) Q) (re : Reliable G target)
    (states : List Q) (pool : ∀ q, q∈states) (size : states.length ≤ 2^(N/step)) :
    2^(N/step)*(select (domain u p) (OnceData G)).length ≤ (domain u p).length := by
  have sm := Nat.le_trans size (Nat.pow_le_pow_right (by decide) rate)
  apply Nat.le_trans _ (exponential hu G re states pool sm)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem semantic_lower {N u p : Nat} {Q : Type} (h : 2*step+1≤N)
    (hu : 2≤u) (rate : N/step≤4*u)
    (G : Graph (Inputs u p) Q) (re : Reliable G target)
    (states : List Q) (pool : ∀ q, q∈states)
    (each : ∀ w, target w → NoRepeat G w) :
    2^(N/step) < states.length := by
  apply Nat.lt_of_not_ge
  intro size
  have ub := unscheduled hu rate G re states pool size
  have sub : (domain u p).length ≤ (select (domain u p) (OnceData G)).length := by
    apply list_bound (positive_nd ..)
    intro w hw
    exact sel_mem.mpr ⟨hw,from_full (each _ ((positive_iff w).mp hw))⟩
  have e := Nat.le_trans (Nat.mul_le_mul_left _ sub) ub
  have atLeast : 2≤N/step := (Nat.le_div_iff_mul_le step_pos).mpr (by omega)
  have many := Nat.pow_le_pow_right (n:=2) (by decide) atLeast
  have t := Nat.le_trans (Nat.mul_le_mul_right _ many) e
  have := inhabited u p
  omega

/- All lengths beyond a fixed threshold. The rate is the explicit reciprocal
   of step, with floor. No analytic approximation or distribution hypothesis. -/
theorem all_lengths {N : Nat} (h : 2*step+1≤N) :
    ∃ u p, 2≤u ∧ p<step ∧
    (coords (width u) degreeN (4*u) p).length=N ∧
    (coords (width u) degreeN (4*u) p).Nodup ∧
    (∀ i, i ∈ coords (width u) degreeN (4*u) p) ∧
    Sensitive (target (m:=width u) (d:=degreeN) (l:=4*u) (p:=p)) ∧
    (domain u p).Nodup ∧ 0 < (domain u p).length ∧
    (∀ w, w ∈ domain u p ↔ target w) ∧
    ∀ (Q : Type) (G : Graph (Inputs u p) Q), Reliable G target →
      ∀ states : List Q, (∀ q, q∈states) →
      (states.length ≤ 2^(N/step) →
        2^(N/step)*(select (domain u p) (OnceData G)).length ≤ (domain u p).length) ∧
      ((∀ w, target w → NoRepeat G w) → 2^(N/step) < states.length) := by
  obtain ⟨u,p,hu,hp,e,k⟩ := choose_size h
  refine ⟨u,p,hu,hp,(total_bits u p).trans e,distinct ..,full,sensitive,
    positive_nd ..,inhabited ..,positive_iff,?_⟩
  intro Q G re states pool
  exact ⟨unscheduled hu k G re states pool,semantic_lower h hu k G re states pool⟩

#print axioms all_lengths

end
end Phase6B.Ports

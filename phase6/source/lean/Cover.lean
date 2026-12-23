import Std

namespace Phase6B.Cover
variable {A : Type}

/- Integer proof of 2^b (T - b - 1)^T < T^T for the relevant range. -/
theorem upper (T i : Nat) :
    (T+1)^i * (T-i) ≤ T^(i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases hi : T ≤ i+1
    · simp [Nat.sub_eq_zero_of_le hi]
    have h : (T+1)*(T-(i+1)) ≤ (T-i)*T := by
      have e : T-i = T-(i+1)+1 := by omega
      rw [e, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul, Nat.mul_comm T]
      omega
    calc
      _ = (T+1)^i * ((T+1)*(T-(i+1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (T+1)^i * ((T-i)*T) := Nat.mul_le_mul_left _ h
      _ ≤ _ := by rw [← Nat.mul_assoc, Nat.pow_succ T (i+1)]; exact Nat.mul_le_mul_right T ih

theorem lower (T i : Nat) : (T+i) * T^i ≤ T * (T+1)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      _ = (T+i+1)*T*T^i := by rw [Nat.mul_assoc, Nat.mul_comm T, Nat.pow_succ, Nat.add_assoc]
      _ ≤ (T+i)*(T+1)*T^i := by
        apply Nat.mul_le_mul_right
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      _ = (T+i)*T^i*(T+1) := by rw [Nat.mul_assoc, Nat.mul_comm (T+1), Nat.mul_assoc]
      _ ≤ _ := by rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih

theorem decay {T b : Nat} (hb : b+1 < T) :
    2^b * (T-(b+1))^T < T^T := by
  have ht : 0 < T := by omega
  have h : 2*T^T ≤ (T+1)^T := by
    apply Nat.le_of_mul_le_mul_left _ ht
    rw [← Nat.mul_assoc, Nat.mul_two]
    exact lower T T
  have ha := Nat.pow_le_pow_left (upper T (b+1)) T
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (b+1) T, Nat.pow_mul,
      ← Nat.pow_mul T, Nat.mul_comm (b+1+1) T, Nat.pow_mul] at ha
  have hc := Nat.le_trans (Nat.mul_le_mul_right ((T-(b+1))^T) (Nat.pow_le_pow_left h (b+1))) ha
  rw [Nat.mul_pow, Nat.mul_comm (2^(b+1)), Nat.mul_assoc, Nat.pow_succ (T^T) (b+1)] at hc
  have hh := Nat.le_of_mul_le_mul_left hc (Nat.pow_pos (Nat.pow_pos ht))
  rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at hh
  have hp : 0 < T^T := Nat.pow_pos ht
  omega

/- A list is a set of samples if distinct, or a multiset otherwise.
   A "test" is any admissible sound small circuit evaluated on those samples. -/
def rest (g : A → Bool) (xs : List A) := xs.filter (fun x => !(g x))

def AvoidsCover (good : (A → Bool) → Prop) (xs : List A) (T : Nat) :=
  ∀ gs : List (A → Bool), (∀ g ∈ gs, good g) → gs.length ≤ T →
    0 < (gs.foldl (fun l g => rest g l) xs).length

theorem heavy_step {T b : Nat} {xs : List A} {g : A → Bool}
    (hh : (b+1)*xs.length < T*(xs.length-(rest g xs).length)) :
    T * (rest g xs).length ≤ (T-(b+1))*xs.length := by
  rw [Nat.mul_sub] at hh
  rw [Nat.sub_mul]
  omega

theorem iterate {T b : Nat}
    (good : (A → Bool) → Prop) (xs : List A)
    (heavy : ∀ ys : List A, ys.Sublist xs → 0 < ys.length →
      ∃ g, good g ∧ (b+1)*ys.length < T*(ys.length - (rest g ys).length))
    (k : Nat) :
    ∃ gs : List (A → Bool), (∀ g ∈ gs, good g) ∧ gs.length ≤ k ∧
      let ys := gs.foldl (fun l g => rest g l) xs
      ys.Sublist xs ∧ T^k * ys.length ≤ (T-(b+1))^k * xs.length := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨gs,hg,hk,hsub,hbound⟩ := ih
    let ys := gs.foldl (fun l g => rest g l) xs
    by_cases hy : 0 < ys.length
    · obtain ⟨g,gg,hh⟩ := heavy ys hsub hy
      refine ⟨gs ++ [g], ?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with h|h
        · exact hg a h
        · have : a = g := by simpa using h
          exact this.symm ▸ gg
      · simp [hk]
      · rw [List.foldl_append]
        change (rest g ys).Sublist xs ∧ T^(k+1)*(rest g ys).length ≤ _
        refine ⟨List.Sublist.trans (List.filter_sublist) hsub, ?_⟩
        calc
          _ = T^k*(T*(rest g ys).length) := by rw [Nat.pow_succ, Nat.mul_assoc]
          _ ≤ T^k*((T-(b+1))*ys.length) := Nat.mul_le_mul_left _ (heavy_step hh)
          _ = (T-(b+1))*(T^k*ys.length) := by rw [Nat.mul_left_comm]
          _ ≤ (T-(b+1))*((T-(b+1))^k * xs.length) := Nat.mul_le_mul_left _ hbound
          _ = _ := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (T-(b+1))]
    · refine ⟨gs,hg,Nat.le_succ_of_le hk,hsub,?_⟩
      change T^(k+1) * ys.length ≤ _
      have : ys.length = 0 := by omega
      simp [this]

theorem common_hard_set {T b : Nat} (hb : b+1 < T)
    (good : (A → Bool) → Prop) (xs : List A) (size : xs.length ≤ 2^b)
    (noCover : AvoidsCover good xs T) :
    ∃ ys : List A, ys.Sublist xs ∧ 0 < ys.length ∧
      ∀ g, good g → T*(ys.length-(rest g ys).length) ≤ (b+1)*ys.length := by
  classical
  apply Classical.byContradiction
  intro bad
  have heavy : ∀ ys : List A, ys.Sublist xs → 0 < ys.length →
      ∃ g, good g ∧ (b+1)*ys.length < T*(ys.length - (rest g ys).length) := by
    intro ys h p
    apply Classical.byContradiction
    intro hn
    apply bad
    refine ⟨ys,h,p,?_⟩
    intro g hg
    exact Nat.le_of_not_gt (fun hgt => hn ⟨g,hg,hgt⟩)
  obtain ⟨gs,hg,hk,_,hbound⟩ := iterate good xs heavy T
  have h1 := noCover gs hg hk
  have h2 := Nat.mul_le_mul_left (T^T) h1
  rw [Nat.mul_one] at h2
  have h3 := Nat.le_trans (Nat.le_trans h2 hbound) (Nat.mul_le_mul_left _ size)
  rw [Nat.mul_comm _ (2^b)] at h3
  exact Nat.not_le_of_gt (decay hb) h3

#print axioms decay
#print axioms common_hard_set
end Phase6B.Cover

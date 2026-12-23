import Packing

/- Finite, integer-only entropy saving for the block mask code. -/
namespace Phase6B.Charges
open Classical Phase6B.Semantic Phase6B.Packing Phase6B.LocalCount Phase6B.Visits
noncomputable section
variable {A B Q : Type}

def cost (n h D k : Nat) := D^k * (fall h (n-k) * fac k)

theorem decreasing {k n h D : Nat} (le : k < n) (ok : D*n ≤ h-n) :
    cost n h D (k+1) ≤ cost n h D k := by
  have eq : n-k = n-(k+1)+1 := by omega
  have diff : D*(k+1) ≤ h-(n-(k+1)) :=
    Nat.le_trans (Nat.mul_le_mul_left D le) (Nat.le_trans ok (by omega))
  unfold cost
  rw [fac,Nat.pow_succ,eq,fall_last]
  calc
    _ = (D*(k+1)) * (D^k * (fall h (n-(k+1)) * fac k)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ diff
    _ = _ := by ac_rfl

theorem smaller {u v n h D : Nat} (start : u ≤ v) (stop : v ≤ n) (ok : D*n ≤ h-n) :
    cost n h D v ≤ cost n h D u := by
  induction start with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (decreasing stop ok) (ih (by omega))

theorem scale {k h R : Nat} (many : R*k ≤ h-k) :
    R^k*fac k ≤ fall h k := by
  induction k with
  | zero => simp [fac,fall]
  | succ k ih =>
    have low : R*k ≤ R*(k+1) := Nat.mul_le_mul_left R (Nat.le_succ k)
    have diff : R*(k+1) ≤ h-k := by omega
    rw [Nat.pow_succ,fac,fall_last]
    calc
      _ = R^k*fac k * (R*(k+1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (ih (by omega)) diff

theorem saving {H n h K D : Nat} (pos : H ≤ n) (big : n ≤ h)
    (many : (4*D*K)*H ≤ h-n) :
    K^H * (2^(2*H) * cost n h D H) ≤ fall h n := by
  have eq : 2^(2*H) = (4:Nat)^H := by rw [Nat.pow_mul]
  have z := scale (k:=H) (h:=h-(n-H)) (R:=4*D*K) (by omega)
  rw [eq,cost]
  calc
    _ = fall h (n-H) * ((4*D*K)^H * fac H) := by
      rw [Nat.mul_pow,Nat.mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ z
    _ = _ := by rw [← fall_add,Nat.sub_add_cancel pos]

theorem rate {H n h K D S k : Nat} (pos : H ≤ n) (big : n ≤ h)
    (many : (4*D*K)*H ≤ h-n) (len : k ≤ 2*H)
    (bill : fall h n ≤ 2^k * (S*cost n h D H)) :
    K^H ≤ S := by
  apply Nat.le_of_mul_le_mul_right _ (fall_pos big)
  calc
    _ ≤ K^H * (2^k * (S*cost n h D H)) := Nat.mul_le_mul_left _ bill
    _ = S * (K^H * (2^k * cost n h D H)) := by ac_rfl
    _ ≤ S * (K^H * (2^(2*H) * cost n h D H)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) len)))
    _ ≤ _ := Nat.mul_le_mul_left _ (saving pos big many)

theorem binomial (n k : Nat) : Semantic.choose n k ≤ 2^n := by
  induction n generalizing k with
  | zero => cases k <;> simp [Semantic.choose]
  | succ n ih =>
    cases k with
    | zero => exact Nat.pow_pos (by decide)
    | succ k =>
      rw [Semantic.choose,Nat.pow_succ]
      have a := ih k
      have b := ih (k+1)
      omega

#print axioms smaller
#print axioms rate
#print axioms binomial

theorem constant (m : Nat) (f : A → Nat) (L : List A)
    (same : ∀ x ∈ L, f x = m) : total f L = L.length*m := by
  induction L with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total, same _ List.mem_cons_self,ih (fun _ hx => same _
      (List.mem_cons_of_mem _ hx)),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem block_cost {base : List A} {H C h : Nat} {L : List (Block A)}
    (ph : 0 < H) (pc : 0 < C) (leg : Legal base H C L)
    (ok : 2^(64*C)*base.length ≤ h-base.length) :
    total (charge base.length h) (picks (index H C L) (pool L)) ≤
      cost base.length h (2^(64*C)) H := by
  obtain ⟨nd,sub,le⟩ := leg
  have endAt := Nat.le_trans le (list_bound nd sub)
  let k := index H C L
  have same : ∀ J ∈ picks k (pool L), charge base.length h J =
      fall h (base.length-k) * fac k := by
    intro J m
    rw [charge,(picks_good nd m).2.1]
  rw [constant _ _ _ same,picks_len]
  apply Nat.le_trans _ (smaller (Nat.le_max_left _ _) endAt ok)
  apply Nat.mul_le_mul_right
  rw [← Nat.pow_mul]
  exact Nat.le_trans (binomial _ _)
    (Nat.pow_le_pow_right (by decide) (space ph pc L))

variable [DecidableEq A] {G : Program Q B} {g : A → A → A} {R T : B} {s z : A}

def Recorded (G : Program Q B) (g : A → A → A) (s : A) (R : B)
    (states : List Q) (base : List A) (H C : Nat) (W : List (Block A)) (f : A → B) :=
  ∃ L ∈ masks base H C W, ∃ u ∈ states, ∃ J ∈ picks (index H C L) (pool L),
    Cut G g s R u f J

theorem budget (si : SI G R) (states : List Q) (base : List A) (labels : List B)
    (D : List (A → B)) {H C : Nat} (W : List (Block A))
    (bc : ∀ a, a ≠ s → a ≠ z → a ∈ base) (nb : base.Nodup)
    (nd : D.Nodup)
    (domain : ∀ f ∈ D, inj f ∧ f s = R ∧ f z = T ∧ ∀ a ∈ base, f a ∈ labels)
    (ph : 0 < H) (pc : 0 < C) (ok : 2^(64*C)*base.length ≤ labels.length-base.length)
    (cov : ∀ f ∈ D, Recorded G g s R states base H C W f) :
    D.length ≤ 2^W.length * (states.length*cost base.length labels.length (2^(64*C)) H) := by
  let good := fun (L : List (Block A)) f =>
    ∃ u ∈ states, ∃ J ∈ picks (index H C L) (pool L), Cut G g s R u f J
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (masks_length base H C W))
  apply cover_len D (masks base H C W) good _ cov
  intro L mem
  have leg := (sel_mem.mp mem).2
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (block_cost ph pc leg ok))
  apply local_occupancy si states base labels _ _ bc nb _ (sel_nd nd _)
    (fun f hf => domain f (sel_mem.mp hf).1) (fun _ hf => (sel_mem.mp hf).2)
  intro J m
  obtain ⟨n,_,inc⟩ := picks_good leg.1 m
  exact ⟨n,List.Subset.trans inc leg.2.1⟩

#print axioms block_cost
#print axioms budget

end
end Phase6B.Charges

import FirstBatch.I.Fiber
import FirstBatch.I.FlatBounds

/-! Align the original list-counting library with the paper's orientation,
binomial coefficients, and number of vertices. -/

namespace FirstBatch.I
open Phase6B Phase6B.Semantic Phase6B.Triangle Phase6B.Margin Phase6B.Wring Phase6B.Mix
open Phase6B.Eight Phase6B.Segments Phase6B.Seeds Phase6B.Windows Phase6B.Volume
open Phase6B.Frequency
noncomputable section

theorem pascal_choose (n k : ℕ) : Phase6B.Semantic.choose n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [Phase6B.Semantic.choose]
  | succ n ih =>
    cases k with
    | zero => simp [Phase6B.Semantic.choose]
    | succ k => rw [Phase6B.Semantic.choose,ih,ih,Nat.choose_succ_succ]

theorem binomial_volume (n k : ℕ) :
    volume n k = ∑ i ∈ Finset.range (k+1), n.choose i := by
  induction k with
  | zero => simp [vol_zero]
  | succ k ih => rw [Finset.sum_range_succ,accum,ih,pascal_choose]

variable {n : ℕ} {X : Type}

/-- The certificate of the *later* class excludes earlier classes.
The archive's reverse ordering gives precisely this version of (6). -/
theorem lemma8 (q e k : ℕ) (cs : List (ClassRow (Fin n) (Word (Fin n))))
    (ok : ∀ c ∈ cs, BlockOK (fun i x => x i) q e c)
    (early : cs.Pairwise (fun a b => ∀ y ∈ a.1,
      lit (fun i (x : Word (Fin n)) => x i) b.2 y = false)) :
    let total := (cs.map (fun c => c.1.length)).sum
    2 * (k+1) * (total - ∑ i ∈ Finset.range (k+1), n.choose i) ≤ (2*q+e)*total := by
  have h := private_tail (List.finRange n) (coord_nd _) coord_mem
    (fun i (x : Word (Fin n)) => x i) q e k cs.reverse
    (fun c hc => ok c (List.mem_reverse.mp hc)) (List.pairwise_reverse.mpr early)
  rw [List.length_finRange,binomial_volume] at h
  have e : (members cs.reverse).length = (cs.map (fun c => c.1.length)).sum := by
    simp [members,List.length_flatMap,Function.comp_def]
  rwa [e] at h

/-- Corollary 9 with (7) as a literal strict inequality. -/
theorem corollary9 {Y : Type} (xs : List (Word (Fin n))) (nd : xs.Nodup)
    (φ : Word (Fin n) → Y) (q e k s : ℕ) (hc : Private xs φ q)
    (h : 2*(k+1)*(∑ i ∈ Finset.range (k+1), n.choose i)+(2*q+e)*s < 2*(k+1)*s) :
    cnt xs (fun x => ¬Big xs φ e x) < s := by
  apply small_count (List.finRange n) (coord_nd _) coord_mem xs nd φ q e k s hc
  rwa [TailOK,List.length_finRange,binomial_volume]

/-- Lemma 14. Even an empty coordinate set is allowed. Its hypotheses
would force the full set to fit in a single fibre of size strictly below m. -/
theorem lemma14 (xs : List X) (A B C : X → Fin n → Bool) (b : ℕ)
    (ab : apart xs A B) (ac : apart xs A C) (bc : apart xs B C)
    (cab : Cap xs (union A B) b) (cac : Cap xs (union A C) b)
    (cbc : Cap xs (union B C) b)
    (m t : ℕ) (pm : 0 < m) (h : threshold n b m)
    (ls rs : List (Fin n → Bool)) (cv : Covers A B xs ls rs) (mass : 4096^t*m ≤ xs.length) :
    513^t * xs.length ≤ 512^t * (ls.length*rs.length) * b := by
  cases n with
  | succ n =>
    exact partition_count (List.finRange _) (coord_nd _) coord_mem (by simp)
      xs A B C b ab ac bc cab cac cbc m t pm (by rwa [List.length_finRange]) ls rs cv mass
  | zero =>
    have hx := cab (fun _ => false)
    have e : (fun x => union A B x = fun _ => false) = (fun _ => True) := by
      funext x
      exact propext (iff_true_intro (funext fun i => Fin.elim0 i))
    rw [e] at hx
    simp [cnt,select] at hx
    have a := h 0 le_rfl (by decide)
    rw [vol_zero] at a
    have z := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4096^t)).trans mass
    simp at a
    omega

/-- Lemma 15, independently of the chosen shift predicate. -/
theorem lemma15 {Q : Type} [Finite Q] {b r : ℕ} (big : 100 ≤ b)
    (hr : r ≤ 2^(Volume.gap*b)) (len : n=block*b)
    (F : Word (Fin n) → Prop) (se : Sensitive F) (rf : RectFree F r)
    (G : Graph (Fin n) Q) (re : Reliable G F) :
    Nat.card {x : Word (Fin n) // F x ∧ NoRepeat G x} ≤
      (Nat.card Q)^7 * 2^(n-b+4) := by
  obtain ⟨pool,full,sz⟩ := Flat.pool Q
  subst n
  let p := fun x => F x ∧ NoRepeat G x
  let xs := select (allBits (block*b)) p
  rw [Flat.list_card xs p (sel_nd (bit_nd _) _) (fun x =>
    sel_mem.trans (and_iff_right (bit_mem x))),←sz]
  exact no_repeat_bound big hr (coord_nd _) coord_mem List.length_finRange
    se rf re pool full xs (sel_nd (bit_nd _) _) (fun _ h => (sel_mem.mp h).2.2)

#print axioms lemma8
#print axioms corollary9
#print axioms lemma14
#print axioms lemma15
end
end FirstBatch.I

import FirstBatch.II.IllustrationFigure

/-!
# The introductory marked-bit task and the square-root bound

At every positive length construct a maximizing partition explicitly.
The remainder after a square is put in the last block.
-/

namespace FirstBatch.II.Illustration

theorem one_mark {n : ℕ} (x y : Word Bool n) (b : Bool) :
    Pattern.basePattern.task n x y b ↔
      ∃ i : Fin n, Mark y.val i.val ∧ readBit x.val i.val = b := by
  constructor
  · rintro ⟨u,⟨hx,_⟩,p,hp,hm⟩
    change ℕ at u
    change x.val.length = u+1 at hx
    have e := x.property.symm.trans hx
    change Fin (u+1) at p
    exact ⟨⟨p.val,e.symm ▸ p.isLt⟩,hp,hm p rfl⟩
  · rintro ⟨i,hi,hh⟩
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    have e : n-1+1 = n := Nat.sub_add_cancel hn
    let j : Fin (n-1+1) := ⟨i.val,by rw [e]; exact i.isLt⟩
    exact ⟨n-1,⟨x.property.trans e.symm,y.property.trans e.symm⟩,j,hi,
      Net.bundle_mono.mpr hh⟩

theorem one_mark_cost {n : ℕ} (hn : 0 < n) :
    D (Pattern.basePattern.task n) = n := by
  rw [Pattern.deterministic _ hn]
  simpa using (Pair.base (by decide : 0 < 1)).at_power hn

/-- m+1 blocks, normally of length r+1, elongated only in the final block. -/
def rectangle (r extra : ℕ) : ℕ → Partition
  | 0 => .last (r+extra)
  | m+1 => .cons r (rectangle r extra m)

theorem rectangle_stats (r extra m : ℕ) :
    let t := rectangle r extra m
    h t = m+1 ∧ square.width t = (m+1)*(r+1)+extra ∧
      (∀ a < m, width t a = r+1) ∧ width t m = r+1+extra ∧ r+1 ≤ shortest t := by
  induction m with
  | zero =>
    dsimp only
    refine ⟨rfl,?_,fun _ ha => (Nat.not_lt_zero _ ha).elim,?_,?_⟩
    · change r+extra+1 = _
      omega
    · change r+extra+1 = _
      omega
    · change r+1 ≤ r+extra+1
      omega
  | succ m ih =>
    dsimp only at ih ⊢
    obtain ⟨hh,hw,ha,hb,hc⟩ := ih
    change 1+h (rectangle r extra m) = _ ∧
      r+1 + square.width (rectangle r extra m) = _ ∧ _ ∧ _ ∧
      r+1 ≤ min (r+1) (shortest (rectangle r extra m))
    refine ⟨by omega,?_,?_,hb,le_min le_rfl hc⟩
    · rw [hw,Nat.succ_mul (m+1)]
      omega
    · intro a hlt
      cases a with
      | zero => exact rfl
      | succ a => exact ha a (by omega)

theorem area (t : Partition) :
    h t * shortest t ≤ square.width t := by
  induction t with
  | last i =>
    change 1 * (i+1) ≤ i+1
    simp
  | cons i t ih =>
    change (1+h t) * min (i+1) (shortest t) ≤ i+1 + square.width t
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.min_le_left ..)
      ((Nat.mul_le_mul_left _ (Nat.min_le_right ..)).trans ih)

theorem square_le_area (t : Partition) :
    (k t)^2 ≤ h t * k t ∧ h t * k t ≤ square.width t := by
  rw [sq]
  exact ⟨Nat.mul_le_mul_right _ (Nat.min_le_left ..),
    (Nat.mul_le_mul_left _ (Nat.min_le_right ..)).trans (area t)⟩

theorem optimal_partition {n : ℕ} (hn : 0 < n) :
    let r := ⌊Real.sqrt n⌋₊
    ∃ t : Partition, square.width t = n ∧ h t = r ∧
      (∀ a, a+1 < r → width t a = r) ∧ width t (r-1) = r+(n-r^2) ∧
      (∀ a < h t, r ≤ width t a) ∧ k t = r ∧
      IsGreatest {b | ∃ u : Partition, square.width u = n ∧ k u = b} r := by
  intro r
  have he : square.k n = r := (square.deterministic hn).symm.trans (square_cost hn)
  have hp : 0 < r := he ▸ square.k_pos hn
  have hh : r^2 ≤ n := by
    have a := square_pair.k_upper hn
    rwa [pow_one,he] at a
  let t := rectangle (r-1) (n-r^2) (r-1)
  obtain ⟨ht,hw,hj,hl,hs⟩ := rectangle_stats (r-1) (n-r^2) (r-1)
  have e : r-1+1 = r := Nat.sub_add_cancel hp
  rw [e] at ht hw hj hl hs
  have wn : square.width t = n := by rw [hw,← sq]; omega
  have hk : k t = r := min_eq_left (ht.trans_le hs) |>.trans ht
  refine ⟨t,wn,ht,fun a ha => hj a (by omega),hl,
    fun a ha => hs.trans (width_bounds t a ha),hk,⟨t,wn,hk⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have ha := square.value_le u
  rw [hu,he] at ha
  exact ha

/-- This is the fixed length used for every partition of n, with unused
coordinates padded by zeros and no transmission of a block number. -/
theorem padded_summary (t : Partition) :
    let r := ⌊Real.sqrt (square.width t)⌋₊
    ∃ m : k t ≤ r, ∀ (c : (net t).Paint) (p : (net t).Path) b,
      (net t).Mono c p b →
      let bits : Bits r := pad ((net t).readCut c)
      bits (((net t).pick p).castLE m) = b ∧
        ∀ i : Fin r, k t ≤ i.val → bits i = false := by
  intro r
  have he : square.k (square.width t) = r :=
    (square.deterministic (square.F t).pos).symm.trans (square_cost (square.F t).pos)
  refine ⟨(square.value_le t).trans_eq he,?_⟩
  intro c p b hmono bits
  refine ⟨(pad_cast _ _ _).trans ((net t).readCut_correct c p b hmono),?_⟩
  intro i hi
  exact dif_neg (Nat.not_lt.mpr hi)

end FirstBatch.II.Illustration

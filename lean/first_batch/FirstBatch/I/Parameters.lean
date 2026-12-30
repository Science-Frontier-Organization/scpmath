import FirstBatch.I.Combinatorics

/-! The numerical inequalities between the parameters of the eight
pieces in §4.4. All comparisons are integer inequalities. -/

namespace FirstBatch.I
open Phase6B Phase6B.Semantic Phase6B.Triangle Phase6B.Volume Phase6B.Mix Phase6B.Frequency
noncomputable section

/-- The general binomial estimate used twice on page 10. -/
theorem tail {n k j p z : ℕ} (pos : 1 ≤ p) (sum : n = 2*k+j)
    (small : k ≤ (p-1)*j) (spare : 4*p*z ≤ j) :
    (∑ i ∈ Finset.range (k+1), n.choose i) * 2^z ≤ 2^n := by
  rw [←binomial_volume]
  obtain ⟨s,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  subst p
  refine bias (a:=2*s+1) (c:=2*s+2) (b:=2*s+3)
    (i:=s) (p:=4*(s+1)) (j:=j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (4*s^2+7*s+4)
    ?_ ?_ sum (by simpa only [Nat.succ_sub_one] using small) spare
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · ring
  · ring
  · ring_nf
    omega

abbrev P := 2^42

theorem numerical :
    block = (2*P-1)*8*P ∧ gap = 16*P ∧ bigK = (P-1)*(8*P) ∧
    block = 65536*Rates.rounds ∧ 2*P ≤ 2^100 := by decide +kernel

theorem parameters (b r : ℕ) :
    let n := block*b
    let L := 8*P*b
    let z := Rates.rates b r
    n = (2*P-1)*L ∧ z.q = n/4 ∧ z.g = 2*L ∧ z.f = 2*L ∧
    z.h = n/2-z.g ∧ z.e = n/2-z.g ∧ z.k = (P-1)*L ∧ z.j = z.k ∧
    z.s = 2^(n-b) ∧ z.t = n/65536 ∧ z.m = 2^(n-b-12*z.t) := by
  dsimp only [Rates.rates,block,gap,bigK,Rates.rounds,P]
  norm_num
  omega

theorem strict_margins {b : ℕ} (h : 100 ≤ b) :
    let n := block*b
    let t := n/65536
    let g := gap*b
    266*(12*t+92*g+b+4) < 100*(n/2048) ∧
    1394*(94*g+b) < t/512 := by
  dsimp only [block,gap]
  omega

/-- The fixed-signature estimate (10), before summing over the seven vertices. -/
theorem eq10 {ι : Type} [DecidableEq ι] {b r : ℕ} (h : 100 ≤ b)
    (hr : r ≤ 2^(gap*b)) (ls : List ι) (nd : ls.Nodup) (full : ∀ i, i ∈ ls)
    (len : ls.length = block*b) (F : Word ι → Prop) (se : Sensitive F)
    (rf : RectFree F r) (xs : List (Word ι)) (nx : xs.Nodup)
    (d : Signature.Data ls F xs (Rates.rates b r)) :
    xs.length ≤ 9 * 2^(block*b-b) ∧ 9 * 2^(block*b-b) ≤ 2^(block*b-b+4) := by
  have e : Signature.Arithmetic (Rates.rates b r) ls.length := len.symm ▸ Rates.valid h hr
  have u := Signature.eight_bound nd full nx se rf e d
  have z := Rates.final_rate (b:=b) (r:=r)
  simp only [Rates.rates,Rates.recover (by unfold block Rates.rounds; omega :
    b + 12*(Rates.rounds*b) ≤ block*b)] at u z
  omega

#print axioms tail
#print axioms eq10
end
end FirstBatch.I

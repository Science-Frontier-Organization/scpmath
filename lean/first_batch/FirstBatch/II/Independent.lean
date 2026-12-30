import FirstBatch.II.Lower

/-!
# Input-independent random tapes

For finite sender alphabets the stochastic encoder in `Random` can equally
well be implemented with a single, independent private draw before either
input is known. Its law is a product over all possible inputs and seeds.
Conversely push any such draw through the encoder to recover the kernel.
-/

namespace FirstBatch.II
open Finset
noncomputable section

namespace Law
variable {I M T : Type} [Fintype I] [DecidableEq I] [Fintype M] [Fintype T]

def table (μ : I → Law M) : Law (I → M) where
  p := fun w => ∏ i, (μ i).p (w i)
  nonneg := fun _ => prod_nonneg (fun _ _ => Law.nonneg _ _)
  mass := by
    rw [← Fintype.prod_sum (fun i => (μ i).p)]
    simp [Law.mass]

theorem table_mean (μ : I → Law M) (i : I) (f : M → ℝ) :
    (table μ).mean (fun w => f (w i)) = (μ i).mean f := by
  let g : I → M → ℝ := fun j a => (μ j).p a * (if j = i then f a else 1)
  calc
    _ = ∑ w : I → M, ∏ j, g j (w j) := by
      unfold mean
      apply sum_congr rfl
      intro w _
      simp only [g,prod_mul_distrib,table]
      simp
    _ = ∏ j, ∑ a, g j a := (Fintype.prod_sum g).symm
    _ = ∑ a, g i a := by
      apply prod_eq_single_of_mem i (mem_univ _)
      intro j _ hj
      simp [g,hj,(μ j).mass]
    _ = _ := by simp [g,mean]

def map (ν : Law T) (e : T → M) : Law M := by
  classical
  refine ⟨fun a => ∑ t, if e t = a then ν.p t else 0,
    fun _ => sum_nonneg (fun t _ => ?_),?_⟩
  · split
    · exact ν.nonneg _
    · exact le_rfl
  · rw [sum_comm]
    simp [ν.mass]

theorem map_mean (ν : Law T) (e : T → M) (f : M → ℝ) :
    (ν.map e).mean f = ν.mean (fun t => f (e t)) := by
  classical
  simp only [Law.mean,Law.map,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

end Law

variable {X Y O : Type} {coins : Coins} {ε : ℝ} {H : Problem X Y O} {b : ℕ}

/-- S aggregates the public and decoder coins, T contains the sender's
independent private coins. In the private model the sender cannot use S. -/
def Seeded (coins : Coins) (ε : ℝ) (H : Problem X Y O) (b : ℕ) :=
  ∃ (S T : Type) (_ : Fintype S) (_ : Fintype T) (μ : Law S) (ν : Law T)
    (a : S → T → X → Bits b) (d : S → Bits b → Y → O),
    (coins = .priv → ∀ s t v x, a s v x = a t v x) ∧
    ∀ x y o, H x y o → μ.mean (fun s => ν.mean (fun v => err (d s (a s v x) y) o)) ≤ ε

theorem Seeded.random (h : Seeded coins ε H b) : Random coins ε H b := by
  obtain ⟨S,T,_,_,μ,ν,a,d,g,h⟩ := h
  refine ⟨S,inferInstance,μ,fun s x => ν.map (fun t => a s t x),d,?_,?_⟩
  · intro hc s t x
    exact congrArg (Law.map ν) (funext fun v => g hc s t v x)
  · intro x y o hx
    simp only [Law.map_mean]
    exact h _ _ _ hx

theorem Random.seeded [Finite X] (h : Random coins ε H b) : Seeded coins ε H b := by
  classical
  letI := Fintype.ofFinite X
  obtain ⟨S,_,μ,a,d,g,h⟩ := h
  obtain ⟨s₀,_⟩ := μ.support
  let u : S → S := fun s => if coins = .priv then s₀ else s
  let w : S × X → Law (Bits b) := fun i => a i.1 i.2
  refine ⟨S,S × X → Bits b,inferInstance,inferInstance,μ,Law.table w,
    fun s t x => t (u s,x),d,?_,?_⟩
  · intro hc s t v x
    simp [u,hc]
  · intro x y o hx
    refine le_trans (le_of_eq ?_) (h _ _ _ hx)
    congr 1
    funext s
    rw [Law.table_mean w (u s,x) (fun m => err (d s m y) o)]
    have e : w (u s,x) = a s x := by
      by_cases hc : coins = .priv
      · exact g hc _ _ _
      · simp [w,u,hc]
    rw [e]

theorem random_iff_seeded [Finite X] : Random coins ε H b ↔ Seeded coins ε H b :=
  ⟨Random.seeded,Seeded.random⟩

end
end FirstBatch.II

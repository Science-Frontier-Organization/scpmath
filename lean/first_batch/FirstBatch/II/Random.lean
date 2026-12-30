import FirstBatch.II.Exact
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Randomized one-way communication

The seed is input-independent. Public coins may include the decoder's
private randomness, and the sender still has an arbitrary conditional
distribution on messages. In the private model the conditional encoder
does not depend on the decoder's seed. For finite tasks, any distribution
of decoder coins can be grouped by their finitely many response tables.
-/

namespace FirstBatch.II
open Finset

variable {X Y U V O W M S : Type} {b : ℕ} {ε : ℝ}

structure Law (S : Type) [Fintype S] where
  p : S → ℝ
  nonneg : ∀ s, 0 ≤ p s
  mass : (∑ s, p s) = 1

namespace Law
variable [Fintype S]

noncomputable def pure (a : S) : Law S := by
  classical
  exact ⟨fun s => if s = a then 1 else 0,fun s => by dsimp; split <;> simp,by simp⟩

noncomputable def mean (μ : Law S) (f : S → ℝ) := ∑ s, μ.p s * f s

@[simp] theorem pure_mean (a : S) (f : S → ℝ) : (pure a).mean f = f a := by
  classical
  simp [pure,mean,ite_mul]

@[simp] theorem mean_const (μ : Law S) (c : ℝ) : μ.mean (fun _ => c) = c := by
  simp only [mean,← Finset.sum_mul,μ.mass,one_mul]

theorem mono (μ : Law S) {f g : S → ℝ} (h : ∀ s, f s ≤ g s) : μ.mean f ≤ μ.mean g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (μ.nonneg s)

theorem mean_add (μ : Law S) (f g : S → ℝ) :
    μ.mean (fun s => f s + g s) = μ.mean f + μ.mean g := by
  simp [mean,mul_add,Finset.sum_add_distrib]

theorem mean_sub (μ : Law S) (f g : S → ℝ) :
    μ.mean (fun s => f s - g s) = μ.mean f - μ.mean g := by
  simp [mean,mul_sub,Finset.sum_sub_distrib]

theorem mean_mul (μ : Law S) (a : ℝ) (f : S → ℝ) :
    μ.mean (fun s => a * f s) = a * μ.mean f := by
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mean_sum {T : Type} [Fintype T] (μ : Law S) (f : T → S → ℝ) :
    μ.mean (fun s => ∑ i, f i s) = ∑ i, μ.mean (f i) := by
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_comm

theorem prob_le (μ : Law S) (s : S) : μ.p s ≤ 1 :=
  (single_le_sum (f := μ.p) (fun z _ => μ.nonneg z) (mem_univ s)).trans_eq μ.mass

theorem mean_nonneg (μ : Law S) {f : S → ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ μ.mean f :=
  (μ.mean_const 0).symm.trans_le (μ.mono h)

theorem support (μ : Law S) : ∃ s, 0 < μ.p s := by
  by_contra g
  have le : (∑ s, μ.p s) ≤ 0 :=
    sum_nonpos (fun i _ => not_lt.mp (fun h => g ⟨i,h⟩))
  rw [μ.mass] at le
  exact not_le_of_gt one_pos le

theorem zero_support (μ : Law S) {f : S → ℝ} (h : ∀ s, 0 ≤ f s)
    (z : μ.mean f ≤ 0) {s : S} (hs : 0 < μ.p s) : f s = 0 := by
  have le := single_le_sum (f := fun i => μ.p i * f i)
    (fun i _ => mul_nonneg (μ.nonneg i) (h i)) (mem_univ s)
  have he := le.trans z
  exact le_antisymm (le_of_not_gt (fun a => not_le_of_gt (mul_pos hs a) he)) (h _)

end Law

noncomputable def err (a b : O) : ℝ := by
  classical
  exact if a = b then 0 else 1

@[simp] theorem err_self (a : O) : err a a = 0 := by simp [err]

theorem err_nonneg (a b : O) : 0 ≤ err a b := by
  unfold err; split <;> simp

theorem err_zero {a b : O} (h : err a b = 0) : a = b := by
  unfold err at h
  split at h
  · assumption
  · exact False.elim (one_ne_zero h)

theorem err_map (f : O → W) (a b : O) : err (f a) (f b) ≤ err a b := by
  unfold err
  split <;> split <;> simp_all

inductive Coins where
  | pub
  | priv

/-- For each legal pair the error is averaged over the same input-independent
seed and Alice's message, and bounded separately for that pair. -/
def Random (coins : Coins) (ε : ℝ) (H : Problem X Y O) (b : ℕ) :=
  ∃ (S : Type) (_ : Fintype S) (μ : Law S)
    (a : S → X → Law (Bits b)) (d : S → Bits b → Y → O),
    (coins = .priv → ∀ s t x, a s x = a t x) ∧
    ∀ x y o, H x y o → μ.mean (fun s => (a s x).mean (fun m => err (d s m y) o)) ≤ ε

noncomputable def Rcost (coins : Coins) (ε : ℝ) (H : Problem X Y O) :=
  minCost (Random coins ε H)

variable {coins : Coins} {F : Task X Y} {G : Task U V}

theorem Deterministic.random {H : Problem X Y O} (h : Deterministic H b)
    (hε : 0 ≤ ε) (coins : Coins) : Random coins ε H b := by
  obtain ⟨a,d,g⟩ := h
  refine ⟨Unit,inferInstance,Law.pure (),fun _ x => Law.pure (a x),fun _ => d,
    fun _ _ _ _ => rfl,?_⟩
  intro x y z hz
  simpa [g _ _ _ hz] using hε

theorem Random.without_error {H : Problem X Y O} (h : Random coins 0 H b) :
    Deterministic H b := by
  obtain ⟨S,_,μ,a,d,_,h⟩ := h
  obtain ⟨s,hs⟩ := μ.support
  let f := fun x => Classical.choose (a s x).support
  refine ⟨f,d s,?_⟩
  intro x y o g
  have e : (a s x).mean (fun m => err (d s m y) o) = 0 :=
    μ.zero_support (f := fun t => (a t x).mean (fun m => err (d t m y) o))
      (fun t => (a t x).mean_nonneg (fun _ => err_nonneg _ _)) (h _ _ _ g) hs
  exact err_zero ((a s x).zero_support (f := fun m => err (d s m y) o)
    (fun _ => err_nonneg _ _) e.le (Classical.choose_spec (a s x).support))

theorem Random.public {H : Problem X Y O} (h : Random coins ε H b) :
    Random .pub ε H b := by
  obtain ⟨S,i,μ,a,d,_,g⟩ := h
  exact ⟨S,i,μ,a,d,(fun he => by cases he),g⟩

theorem Random.pull {H : Problem X Y O} {K : Problem U V W}
    (h : Random coins ε K b) (f : X → U) (g : Y → V) (post : Y → W → O)
    (lift : ∀ x y z, H x y z → ∃ o, K (f x) (g y) o ∧ post y o = z) :
    Random coins ε H b := by
  obtain ⟨S,i,μ,a,d,privateA,bound⟩ := h
  refine ⟨S,i,μ,fun s x => a s (f x),fun s m y => post y (d s m (g y)),
    fun e s t x => privateA e s t (f x),?_⟩
  intro x y z h
  obtain ⟨o,ho,rfl⟩ := lift _ _ _ h
  exact (μ.mono (fun s => (a s (f x)).mono
    (fun m => err_map (post y) (d s m (g y)) o))).trans (bound _ _ _ ho)

theorem Reduces.random (h : Reduces F G) (g : Random coins ε G b) :
    Random coins ε F b := by
  obtain ⟨a,d,h⟩ := h
  exact g.pull a d (fun _ => id) (fun x y z e => ⟨z,h _ _ _ e,rfl⟩)

theorem SameCost.random_eq (h : SameCost F G) (coins : Coins) (ε : ℝ) :
    Rcost coins ε F = Rcost coins ε G := by
  have e : Random coins ε F = Random coins ε G :=
    funext fun _ => propext ⟨h.2.random,h.1.random⟩
  exact congrArg minCost e

theorem Rcost.zero {H : Problem X Y O} (coins : Coins) : Rcost coins 0 H = D H := by
  have e : Random coins 0 H = Deterministic H :=
    funext fun _ => propext ⟨Random.without_error,fun h => h.random le_rfl coins⟩
  exact congrArg minCost e

theorem Random.positive {x x' : X} (a : Conflict F x x') (h : Random coins ε F b)
    (he : ε < 1/2) : 0 < b := by
  by_contra hb
  have e : b = 0 := by omega
  subst b
  obtain ⟨y,o,p,hx,hx',ne⟩ := a
  obtain ⟨S,_,μ,u,d,_,g⟩ := h
  let z : Bits 0 := fun _ => false
  have bound (x : X) (o : Bool) (h : F x y o) :
      μ.mean (fun s => err (d s z y) o) ≤ ε := by
    refine le_trans ?_ (g x y o h)
    apply μ.mono
    intro s
    rw [← (u s x).mean_const (err (d s z y) o)]
    exact (u s x).mono fun m => by rw [Subsingleton.elim m z]
  have one : 1 ≤ μ.mean (fun s => err (d s z y) o + err (d s z y) p) := by
    rw [← μ.mean_const 1]
    apply μ.mono
    intro s
    cases o <;> cases p <;> cases d s z y <;> simp_all [err]
  rw [Law.mean_add] at one
  linarith [bound x o hx,bound x' p hx']

end FirstBatch.II

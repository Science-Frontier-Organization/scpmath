import FirstBatch.IV.PPPBenchData

/-! # Appendix B.2: exact compatibility, dynamic programming and powerset counts

Every retained point is represented using the common denominator of
the certificate. Comparison of the numerator integers therefore tests
the original order of the sampled binary endpoints without rounding. -/

namespace FirstBatch.IV.Poisson.Bench
open Finset

variable {g : Block} {xs : List Event}

lemma run_valid (hg : g ∈ blocks) (hs : xs ∈ g.runs) :
    xs.all (validEvent g) = true ∧ ordered xs = true ∧ agrees xs = true := by
  have h := List.all_eq_true.mp validated g hg
  have h' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 xs hs
  simpa only [Bool.and_eq_true_iff,and_assoc] using h'

lemma compatibility (hg : g ∈ blocks) (hs : xs ∈ g.runs)
    (a : Event) (ha : a ∈ xs) (c : Event) (hc : c ∈ xs) :
    byCell a c = byPoint a c := by
  have h := (run_valid hg hs).2.2
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp h a ha) c hc)

lemma compatible_iff (hg : g ∈ blocks) (hs : xs ∈ g.runs)
    (a : Event) (ha : a ∈ xs) (c : Event) (hc : c ∈ xs) :
    a.i ≤ c.j ↔ a.right ≤ c.left := by
  have h := compatibility hg hs a ha c hc
  simpa only [byCell,byPoint,decide_eq_decide] using h

lemma events_nodup (xs : List Event) (h : ordered xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [ordered,Bool.and_eq_true_iff] at h
    refine List.nodup_cons.mpr ⟨fun hx => ?_,ih h.2⟩
    have e := List.all_eq_true.mp h.1 x hx
    simp at e

def step {α : Type} (fits : α → α → Bool) (l : List (α × ℕ)) (x : α) : List (α × ℕ) :=
  let skip := (l.head?.map Prod.snd).getD 1
  let take := ((l.find? (fun y => fits y.1 x)).map Prod.snd).getD 1
  (x,skip+take) :: l

/-- Previous states are kept in reverse order. The most recent compatible
state is the one selected by a right bisection of the sorted endpoints. -/
def dp {α : Type} (fits : α → α → Bool) (xs : List α) : ℕ :=
  (((xs.foldl (step fits) []).head?).map Prod.snd).getD 1

def selected (xs : List Event) (k : ℕ) : List {x // x ∈ xs} :=
  xs.attach.filter fun x => decide (x.val.i ≤ k)

def prefixSet (xs : List Event) (k : ℕ) := xs.toFinset.filter (fun x => x.i ≤ k)

/-- Every recorded prefix has equal dynamic-programming counts. -/
theorem dp_all_prefixes (hg : g ∈ blocks) (hs : xs ∈ g.runs) (k : ℕ) :
    dp (fun a c => byCell a.val c.val) (selected xs k) =
    dp (fun a c => byPoint a.val c.val) (selected xs k) := by
  refine congrArg (fun f => dp f (selected xs k)) ?_
  funext a c
  exact compatibility hg hs _ a.property _ c.property

/-- Independently, the actual numbers of admissible subsets agree for
every prefix. This argument does not need a DP correctness assumption. -/
theorem packs_all_prefixes (hg : g ∈ blocks) (hs : xs ∈ g.runs) (k : ℕ) :
    countPacks (fun a c => a.i ≤ c.j ∨ c.i ≤ a.j) (prefixSet xs k) =
    countPacks (fun a c => a.right ≤ c.left ∨ c.right ≤ a.left) (prefixSet xs k) := by
  apply countPacks_congr
  intro a ha c hc _
  have ha' := List.mem_toFinset.mp (mem_filter.mp ha).1
  have hc' := List.mem_toFinset.mp (mem_filter.mp hc).1
  exact or_congr (compatible_iff hg hs a ha' c hc') (compatible_iff hg hs c hc' a ha')

theorem all_comparisons :
    total (fun g => g.runs.length*(g.n+1)) = 11124 ∧
    ∀ g ∈ blocks, ∀ xs ∈ g.runs, xs.Nodup ∧
      ∀ k ≤ g.n,
        dp (fun a c => byCell a.val c.val) (selected xs k) =
          dp (fun a c => byPoint a.val c.val) (selected xs k) ∧
        countPacks (fun a c => a.i ≤ c.j ∨ c.i ≤ a.j) (prefixSet xs k) =
          countPacks (fun a c => a.right ≤ c.left ∨ c.right ≤ a.left) (prefixSet xs k) :=
  ⟨counts.2.1,fun _ hg _ hs => ⟨events_nodup _ (run_valid hg hs).2.1,fun k _ =>
    ⟨dp_all_prefixes hg hs k,packs_all_prefixes hg hs k⟩⟩⟩

end FirstBatch.IV.Poisson.Bench

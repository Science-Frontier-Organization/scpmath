import FirstBatch.VI.FootprintEncoding
import FirstBatch.VI.SweepPhysical

/-! # Dedicated registers in Lemma 4.1

The bound counts the address and its single cached reply. It does not
compare the total footprints of a source machine and a compiled machine.
The index n stands for the branch with no real prefetch.
-/

namespace FirstBatch.VI.CacheBits
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

abbrev Register (n : ℕ) := Bits (Nat.clog 2 (n+2) + 1)

def store (n : ℕ) (i : Fin (n+1)) (b : Bool) : Register n :=
  Footprint.cat (Footprint.field (⟨i.val,by omega⟩ : Fin (n+2))) (fun _ : Fin 1 => b)

def location (n : ℕ) (u : Register n) : ℕ :=
  addressOf (Footprint.fst (m := Nat.clog 2 (n+2)) (n := 1) u)

def reply (n : ℕ) (u : Register n) : Bool :=
  Footprint.snd (m := Nat.clog 2 (n+2)) (n := 1) u 0

@[simp] theorem location_store (n) (i : Fin (n+1)) (b) :
    location n (store n i b) = i.val := by
  simp [location,store]

@[simp] theorem reply_store (n) (i : Fin (n+1)) (b) :
    reply n (store n i b) = b := by
  simp [reply,store]

/-- The exact register length used in the proof. This is a sufficient
allocation, without any assertion that it is minimal. -/
theorem dedicated_registers (n : ℕ) :
    ∃ enc : Fin (n+1) × Bool → Bits (Nat.clog 2 (n+2) + 1),
      Function.Injective enc ∧
      ∀ i b, location n (enc (i,b)) = i.val ∧ reply n (enc (i,b)) = b := by
  refine ⟨fun p => store n p.1 p.2,?_,fun i b => ⟨location_store ..,reply_store ..⟩⟩
  rintro ⟨i,b⟩ ⟨j,c⟩ e
  exact Prod.ext (Fin.ext (by simpa using congrArg (location n) e))
    (by simpa using congrArg (reply n) e)

variable {n : ℕ}

def load (x : Tape n) (i : Fin (n+1)) : Register n := store n i (bits x i.val)

/-- Reconstitute the old program-level control word at simulated state q. -/
def stateWord (n : ℕ) (u : Register n) (q : ℕ) :=
  box n (location n u) (reply n u) q

theorem load_real (x : Tape n) (i : Fin n) :
    location n (load x i.castSucc) = i.val ∧ reply n (load x i.castSucc) = x i ∧
      ask n (location n (load x i.castSucc)) = [i] := by
  simp [load,bits,ask,i.isLt]

theorem load_sentinel (x : Tape n) (r : List (Fin n)) :
    location n (load x (Fin.last n)) = n ∧
      ask n (location n (load x (Fin.last n))) = [] ∧
      saved (location n (load x (Fin.last n))) r = r := by
  simp [load,ask,saved_none]

@[simp] theorem state_load (x : Tape n) (i : Fin (n+1)) (q) :
    stateWord n (load x i) q = box n i.val (bits x i.val) q := by
  simp [stateWord,load]

/-- Every legal address choice is available to the archived cache
program. Its initial transition uses the true reply, not a guessed bit. -/
theorem load_step (P : Program) (t : Term) (C : ℕ → ℕ) (x : Tape n) (i : Fin (n+1)) :
    i.val < (cacheRules P t C).choices n ∧
    (cacheRules P t C).reads n 0 i.val = ask n (location n (load x i)) ∧
    (cacheRules P t C).jump x 0 i.val = stateWord n (load x i) 0 := by
  refine ⟨?_,?_,?_⟩
  · change i.val < (n+2)^(P.guesses+1)
    exact (show i.val < n+2 by omega).trans_le
      (by simpa using (Nat.pow_le_pow_right (by omega : 0<n+2)
        (show 1 ≤ P.guesses+1 by omega)))
  · simp [cacheRules,flat,cached_first,first,Nat.mod_eq_of_lt i.isLt,load]
  · rw [state_load]
    simp only [cacheRules,flat,cached_first,first,Nat.mod_eq_of_lt i.isLt,Action.to]

variable {P : Program} {t : Term} {q v : ℕ}

/-- Each valid simulation step uses the two decoded fields. Its queries
are the old queries with the cached location removed, and the same
register is retained at the next state. -/
theorem cache_step (C : ℕ → ℕ) (x : Tape n) (i : Fin (n+1))
    (hg : P.guard = .read t) (hq : q < P.cap n) (h : live q) (hv : v < P.branching n) :
    let u := load x i
    let s := stateWord n u q
    cachedAct P t (regs n s v) = laterOp P t n (location n u) (reply n u) q v ∧
    (cacheRules P t C).reads n s v = scrub (location n u) ((ordinary P).reads n q v) ∧
    (cacheRules P t C).jump x s v = stateWord n u ((ordinary P).jump x q v) := by
  have hi := Nat.le_of_lt_succ i.isLt
  simp only [state_load,load,location_store,reply_store,stateWord]
  exact ⟨cached_later _ _ hi _ h _,cached_valid hg hi h hq hv⟩

/-- Exact simulation in both directions for every remaining run length,
using precisely the stored register value. -/
theorem cache_run {C : ℕ → ℕ} (x : Tape n) (i : Fin (n+1)) (k q : ℕ) (r : List (Fin n))
    (room : ceiling P n ≤ C n) (hg : P.guard = .read t) :
    Goes (cacheRules P t C) x k (stateWord n (load x i) q) r ↔
      ∃ z, Goes (ordinary P) x k q z ∧ r = scrub (location n (load x i)) z := by
  rw [state_load]
  simp only [load,location_store]
  have hi := Nat.le_of_lt_succ i.isLt
  constructor
  · exact inner_uncache hg hi
  · rintro ⟨z,p,rfl⟩
    exact inner_cache room hg hi p

/-- Lemma 4.1 with its address and reply recorded explicitly. The same
fixed machine works for all input lengths and all choices of prefetch. -/
theorem lemma41_registers (A : Machine) :
    ∃ B : Machine, ∀ n (x : Tape n) r, Sweep.Accepted B x r ↔
      ∃ (i : Fin (n+1)) (u : Bits (Nat.clog 2 (n+2) + 1)) (z : List (Fin n)),
        u = load x i ∧ location n u = i.val ∧ reply n u = bits x i.val ∧
        Sweep.Accepted A x z ∧ r = ask n (location n u) ++ scrub (location n u) z := by
  obtain ⟨B,h⟩ := Sweep.lemma41 A
  refine ⟨B,fun n x r => ?_⟩
  rw [h]
  constructor
  · rintro ⟨i,z,hi,a,rfl⟩
    refine ⟨⟨i,Nat.lt_succ_of_le hi⟩,_,z,rfl,?_,?_,a,?_⟩ <;> simp [load,saved]
  · rintro ⟨i,u,z,_,e,_,a,g⟩
    exact ⟨location n u,z,e.trans_le (Nat.le_of_lt_succ i.isLt),a,g⟩

#print axioms location_store
#print axioms reply_store
#print axioms dedicated_registers
#print axioms load_real
#print axioms load_sentinel
#print axioms state_load
#print axioms load_step
#print axioms cache_step
#print axioms cache_run
#print axioms lemma41_registers

end FirstBatch.VI.CacheBits

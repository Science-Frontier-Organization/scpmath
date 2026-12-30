import FirstBatch.VI.CounterPick
import Tabulate

/-! # VI. Layout of a round and a single polynomial bound for all work registers -/

namespace FirstBatch.VI.Counter
open Phase7B Phase7B.Uniform Phase7B.Probe

variable {k n i j a b m : ℕ} {x : Tape n} {r s u v : R}
  {t w : List (Fin n)} {c d : Code}
open Function

namespace Sim
variable {P : Program} {A : Term} {q : P.Q n} {z : P.V n}

/-- Register 3 is the shared source of the empty environment's zero indices.
Register 4 carries the loop flag at round boundaries. -/
def src : Sources := ⟨0,1,2,fun _ => 3⟩

lemma src_below : src.Below 4 := ⟨by decide,by decide,by decide,fun _ => Nat.lt_succ_self 3⟩

def flag : Term :=
  .cond .state (.val 1) (.val 1) (.cond (.val 2) .state (.val 1) (.val 0))

lemma flag_live (q : P.Q n) (z : P.V n) :
    flag.eval (P.env n q z) ≠ 0 ↔ P.active n q := by
  simp only [flag,Term.eval,Program.env,Program.active]
  split
  · omega
  split <;> omega

def base (P : Program) (n : ℕ) := n + P.cap n + P.branching n

def need (P : Program) (n : ℕ) (t : Term) : ℕ := 2*(t.limit (base P n)+1)

structure Room (P : Program) (A : Term) (n k : ℕ) : Prop where
  one : 1 < k
  choices : P.branching n < k
  count : need P n (powerWord P.guesses) < k
  guard : need P n A < k
  yes : need P n (P.clip P.yes) < k
  no : need P n (P.clip P.no) < k
  flag : need P n Sim.flag < k

theorem room_poly (P : Program) (A : Term) :
    ∃ d : ℕ, ∀ n k, (n+2)^d ≤ k → Room P A n k := by
  have hb : Poly (base P) :=
    (Poly.size.add (Poly.pow (P.power+2))).add (Poly.pow P.guesses)
  have h (t : Term) : Poly (fun n => need P n t) :=
    (Poly.konst 2).mul ((Term.limit_poly hb t).add (Poly.konst 1))
  obtain ⟨d,hd⟩ := ((((((Poly.konst 2).add (Poly.pow P.guesses)).add
    (h (powerWord P.guesses))).add (h A)).add (h (P.clip P.yes))).add
    (h (P.clip P.no))).add (h flag)
  refine ⟨d,fun n k hk => ?_⟩
  have hu := Nat.le_trans (hd n) hk
  dsimp only at hu
  constructor <;> (try unfold Program.branching) <;> omega

def Loaded (q : P.Q n) (z : P.V n) (r : R) : Prop := src.Reads (P.env n q z) r

def blank (P : Program) (n : ℕ) : P.V n :=
  ⟨0,Nat.pow_pos (by omega)⟩

structure Ready (q : P.Q n) (r : R) : Prop where
  loaded : Loaded q (blank P n) r
  live : r 4 ≠ 0 ↔ P.active n q

lemma accept_start (hk : 1 < k) (P : Program) :
    ∃ s, Exec k x (literal 4 1) (init n) s [] ∧ Ready (P.start n) s := by
  refine ⟨_,exec_literal _ _ hk,?_,?_⟩
  · exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  · rw [update_self]
    exact ⟨fun _ => ⟨Nat.zero_ne_one,by change (0:ℕ) ≠ 2;decide⟩,fun _ => by decide⟩

end Sim
end FirstBatch.VI.Counter

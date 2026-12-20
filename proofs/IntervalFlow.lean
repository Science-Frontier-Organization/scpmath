import Std
/- The H2 interval decision algorithm. Counts with a prescribed parity
   are first written as p+2*x, as described in the accompanying proof. -/
namespace IntervalFlow

structure Link where
  lower : Int
  upper : Int
  minLoss : Int
  maxLoss : Int

def follows (a : Int) (e : Link) (b : Int) :=
  e.lower ≤ b ∧ b ≤ e.upper ∧ e.minLoss ≤ a-b ∧ a-b ≤ e.maxLoss

def lowerEnd (lo : Int) (e : Link) := max e.lower (lo-e.maxLoss)
def upperEnd (hi : Int) (e : Link) := min e.upper (hi-e.minLoss)

theorem transfer (lo hi b : Int) (e : Link) :
    (∃ a : Int, lo ≤ a ∧ a ≤ hi ∧ follows a e b) ↔
     (lo ≤ hi ∧ e.minLoss ≤ e.maxLoss ∧
       lowerEnd lo e ≤ b ∧ b ≤ upperEnd hi e) := by
  unfold follows lowerEnd upperEnd
  constructor
  · rintro ⟨a,ha⟩
    omega
  · intro h
    exact ⟨max lo (b+e.minLoss), by omega⟩

def chain (a : Int) : List Link → Prop
  | [] => True
  | e :: es => ∃ b : Int, follows a e b ∧ chain b es

def accept (lo hi : Int) : List Link → Prop
  | [] => lo ≤ hi
  | e :: es => lo ≤ hi ∧ e.minLoss ≤ e.maxLoss ∧
              accept (lowerEnd lo e) (upperEnd hi e) es

theorem scan (lo hi : Int) (es : List Link) :
    accept lo hi es ↔ ∃ a : Int, lo ≤ a ∧ a ≤ hi ∧ chain a es := by
  induction es generalizing lo hi with
  | nil =>
    simp only [accept,chain]
    exact ⟨fun h => ⟨lo,by omega,h,True.intro⟩, by rintro ⟨x,h⟩; omega⟩
  | cons e es ih =>
    rw [accept,ih]
    constructor
    · rintro ⟨h1,h2,b,h3,h4,h5⟩
      obtain ⟨a,ha,hb,hc⟩ := (transfer lo hi b e).mpr ⟨h1,h2,h3,h4⟩
      exact ⟨a,ha,hb,by rw [chain]; exact ⟨b,hc,h5⟩⟩
    · rintro ⟨a,h1,h2,h3⟩
      rw [chain] at h3
      obtain ⟨b,hb,hc⟩ := h3
      obtain ⟨u,v,w,z⟩ := (transfer lo hi b e).mp ⟨a,h1,h2,hb⟩
      exact ⟨u,v,b,w,z,hc⟩
end IntervalFlow
#print axioms IntervalFlow.transfer
#print axioms IntervalFlow.scan

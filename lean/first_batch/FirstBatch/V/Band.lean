import FirstBatch.V.Good
import FirstBatch.V.Median

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
abbrev Band := ℝ × ℝ
def full : Band := (0,1)
def clip (l u : ℝ) : Band :=
  if max 0 l ≤ min 1 u then (max 0 l, min 1 u) else full
def length (b : Band) := b.2 - b.1
def midpoint (b : Band) := (b.1 + b.2)/2
def covers (b : Band) (y : ℝ) := b.1 ≤ y ∧ y ≤ b.2
def valid (b : Band) := 0 ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ 1

theorem valid_clip (l u : ℝ) : valid (clip l u) := by
  unfold clip
  split_ifs with h
  · exact ⟨le_max_left _ _,h,min_le_left _ _⟩
  · exact ⟨le_rfl,zero_le_one,le_rfl⟩

theorem clip_meas {f g : α → ℝ} (mf : Measurable f) (mg : Measurable g) :
    Measurable (fun x => clip (f x) (g x)) :=
  Measurable.ite (measurableSet_le (measurable_const.max mf) (measurable_const.min mg))
    ((measurable_const.max mf).prodMk (measurable_const.min mg)) measurable_const

theorem midpoint_bound {b : Band} {y : ℝ} (h : covers b y) :
    |midpoint b-y| ≤ length b / 2 := by
  rw [abs_le,midpoint,length]
  constructor <;> linarith [h.1,h.2]

theorem clip_full {x y l u : ℝ} (hp : 0 ≤ l) (hu : u ≤ 1) (hl : x ≤ l)
    (h : l ≤ u) (hr : u ≤ y) :
    clip x y = (max 0 x, min 1 y) ∧ (clip x y).1 ≤ l ∧ u ≤ (clip x y).2 := by
  have a := max_le hp hl
  have b := le_min hu hr
  rw [clip,if_pos (a.trans (h.trans b))]
  exact ⟨rfl,a,b⟩

def radius (m : ℝ) (N : ℕ) := 1040 * √m / ((N:ℝ)+1)

theorem radius_bounds {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (N : ℕ)
    (lo : m/(64*a) ≤ (N:ℝ)+1) (hi : (N:ℝ)+1 ≤ 65*m/a) :
    16*a/√m ≤ radius m N ∧ radius m N ≤ 66560*a/√m := by
  have e := Real.sq_sqrt hm.le
  unfold radius
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [(le_div_iff₀ ha).mp hi]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [(div_le_iff₀ (by positivity)).mp lo]

def groupBand (H : ℕ) (m : ℝ) (w : Path) :=
  let r := radius m (done (cost H) m w)
  clip (raw H m w - r) (raw H m w + rawJ H m w + 2*r)

theorem meas_group {H : ℕ} {m : ℝ} (h : 0 < H) (hm : 0 ≤ m) :
    Measurable (groupBand H m) := by
  have r := (measurable_of_countable (radius m)).comp ((cost_bounds h).meas_done hm)
  have z := (cost_bounds h).meas_stopped hm (meas_obs H)
  have j := (cost_bounds h).meas_stopped hm (meas_proxy H)
  exact clip_meas (z.sub r) ((z.add j).add (r.const_mul _))

def tight (l u e : ℝ) (b : Band) :=
  (l-e ≤ b.1 ∧ b.1 ≤ l) ∧ (l+u ≤ b.2 ∧ b.2 ≤ l+u+e)

theorem group_tight {H : ℕ} {m a l u : ℝ} {w : Path} (hm : 0 < m)
    (ha : 0 < a) (hl : 0 ≤ l) (hu : 0 ≤ u) (hle : l+u ≤ 1)
    (g : good H m a l u w) :
    tight l u (4 * (66560*a/√m)) (groupBand H m w) ∧
      length (groupBand H m w) ≤ u + 4 * (66560*a/√m) := by
  let r := radius m (done (cost H) m w)
  let z := raw H m w
  let j := rawJ H m w
  have q : 16*a/√m ≤ r ∧ r ≤ 66560*a/√m := radius_bounds hm ha _ g.1 g.2.1
  have b : |z-l| ≤ r := g.2.2.1.trans q.1
  have d : |j-u| ≤ r := g.2.2.2.trans q.1
  rw [abs_le] at b d
  have step := clip_full hl hle (x:=z-r) (y:=z+j+2*r) (by linarith) (by linarith) (by linarith)
  have e : groupBand H m w = (max 0 (z-r),min 1 (z+j+2*r)) := step.1
  have low := le_max_right (0:ℝ) (z-r)
  have high := min_le_right (1:ℝ) (z+j+2*r)
  rw [e]
  change tight l u _ _ ∧ min 1 (z+j+2*r) - max 0 (z-r) ≤ _
  have p := (clip_full hl hle (x:=z-r) (y:=z+j+2*r)
    (by linarith) (by linarith) (by linarith)).2
  rw [step.1] at p
  exact ⟨⟨⟨by dsimp; linarith,p.1⟩,⟨p.2,by dsimp; linarith⟩⟩,by linarith⟩

def combine (k : ℕ) (b : ℕ → Band) :=
  clip (median k (fun i => (b i).1)) (median k (fun i => (b i).2))

theorem combine_tight {k : ℕ} {b : ℕ → Band} {G : Finset ℕ} {l u e y : ℝ}
    (hs : G ⊆ range (2*k+1)) (hg : k < G.card) (hl : 0 ≤ l) (hu : l+u ≤ 1)
    (he : 0 ≤ e) (hy : l ≤ y) (hy' : y ≤ l+u) (h : ∀ i ∈ G, tight l u e (b i)) :
    covers (combine k b) y ∧ length (combine k b) ≤ u+2*e := by
  have lo := middle (f:=fun i => (b i).1) hs hg (L:=l-e) (by linarith) (fun i hi => (h i hi).1)
  have hi := middle (f:=fun i => (b i).2) hs hg hu (fun i h' => (h i h').2)
  have z := clip_full hl hu lo.2 (hy.trans hy') hi.1
  refine ⟨⟨z.2.1.trans hy,hy'.trans z.2.2⟩,?_⟩
  unfold length combine
  rw [z.1]
  refine (sub_le_sub (min_le_right _ _) (le_max_right _ _)).trans ?_
  linarith

end
end FirstBatch.V

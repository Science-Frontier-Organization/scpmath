import Mix

/- Quantitative finite eight-piece argument. The shared endpoints are used
   only through Mixes. All parameters here are natural numbers. -/
namespace Phase6B.Signature
open Classical Phase6B.Semantic Phase6B.Triangle Phase6B.Wring
open Phase6B.Margin Phase6B.Frequency Phase6B.Mix
noncomputable section

variable {I X : Type}

structure Rates where
  q : Nat  -- quarter length
  h : Nat  -- shortened half length
  g : Nat  -- omitted piece length
  e : Nat  -- quarter frequency exponent
  f : Nat  -- shortened half frequency exponent
  k : Nat  -- first binomial cutoff
  j : Nat  -- second binomial cutoff
  r : Nat  -- forbidden rectangle side
  s : Nat  -- upper bound on the number of low-frequency words per test
  m : Nat  -- size at which a biased coordinate is impossible
  t : Nat  -- number of density steps

def U (z : Rates) (n : Nat) := 2^n / 2^z.e
def B (z : Rates) (n : Nat) := (volume n z.g * (z.r * 2^z.g))^2

structure Arithmetic (z : Rates) (n : Nat) : Prop where
  pos : 0<n
  quarter : TailOK n z.q z.e z.k z.s
  half : TailOK n z.h z.f z.j z.s
  size : z.r ≤ 2^z.f
  mp : 0<z.m
  ball : threshold n (B z n) z.m
  impossible : 512^z.t*(U z n*U z n)*B z n < 513^z.t*(4096^z.t*z.m)

structure Piece (ls : List I) (F : Word I → Prop) (xs : List (Word I))
    (A : Support I) (q : Nat) : Prop where
  mix : Mixes F xs A
  width : ∀ x ∈ xs, (supp ls (A x)).length ≤ q

structure Split (ls : List I) (F : Word I → Prop) (xs : List (Word I))
    (z : Rates) (P : Support I) where
  left : Support I
  right : Support I
  pl : Piece ls F xs left z.h
  pr : Piece ls F xs right z.h
  tl : Trim ls xs P left z.g
  tr : Trim ls xs (dual P) right z.g

structure Data (ls : List I) (F : Word I → Prop) (xs : List (Word I)) (z : Rates) where
  a : Support I
  b : Support I
  c : Support I
  pa : Piece ls F xs a z.q
  pb : Piece ls F xs b z.q
  ab : apart xs a b
  ac : apart xs a c
  bc : apart xs b c
  hab : Split ls F xs z (union a b)
  hac : Split ls F xs z (union a c)
  hbc : Split ls F xs z (union b c)

def Common (ts : List (X → Prop)) (x : X) := ∀ p ∈ ts, p x

theorem all_pass (xs : List X) (ts : List (X → Prop)) (s : Nat)
    (bad : ∀ p ∈ ts, cnt xs (fun x => ¬p x) ≤ s) :
    xs.length ≤ (select xs (Common ts)).length + ts.length*s := by
  have spl := split_len xs (Common ts)
  let ys := select xs (fun x => ¬Common ts x)
  have sub : ys.Sublist xs := List.filter_sublist
  have few : ys.length ≤ ts.length*s := by
    apply cover_len ys ts (fun p x => ¬p x) s
    · intro x hx
      have e := (sel_mem.mp hx).2
      apply Classical.byContradiction
      intro no
      exact e (fun p hp => Classical.byContradiction (fun n => no ⟨p,hp,n⟩))
    · intro p hp
      have h : (select ys (fun x => ¬p x)).Sublist (select xs (fun x => ¬p x)) :=
        sub.filter _
      exact Nat.le_trans h.length_le (bad p hp)
  exact Nat.le_trans (Nat.le_of_eq spl.symm) (Nat.add_le_add_left few _)

variable {ls : List I} {F : Word I → Prop} {xs : List (Word I)} {z : Rates}

def conditions (d : Data ls F xs z) : List (Word I → Prop) :=
  [Big xs (tag d.a) z.e,Big xs (tag d.b) z.e,
   Big xs (tag d.hab.left) z.f,Big xs (tag d.hab.right) z.f,
   Big xs (tag d.hac.left) z.f,Big xs (tag d.hac.right) z.f,
   Big xs (tag d.hbc.left) z.f,Big xs (tag d.hbc.right) z.f]

theorem retain [DecidableEq I] (nd : ls.Nodup)
    (full : ∀ i, i ∈ ls) (nx : xs.Nodup) (se : Sensitive F)
    (h : Arithmetic z ls.length) (d : Data ls F xs z) :
    xs.length ≤ (select xs (Common (conditions d))).length + 8*z.s := by
  have single : ∀ A, Piece ls F xs A z.q →
      cnt xs (fun x => ¬Big xs (tag A) z.e x) ≤ z.s := by
    intro A w
    exact Nat.le_of_lt (small_count ls nd full xs nx _ _ _ _ _
      (private_tag ls full se w.mix _ w.width) h.quarter)
  have half : ∀ A, Piece ls F xs A z.h →
      cnt xs (fun x => ¬Big xs (tag A) z.f x) ≤ z.s := by
    intro A w
    exact Nat.le_of_lt (small_count ls nd full xs nx _ _ _ _ _
      (private_tag ls full se w.mix _ w.width) h.half)
  apply all_pass xs (conditions d) z.s
  intro p hp
  simp only [conditions,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact single _ d.pa
  · exact single _ d.pb
  · exact half _ d.hab.pl
  · exact half _ d.hab.pr
  · exact half _ d.hac.pl
  · exact half _ d.hac.pr
  · exact half _ d.hbc.pl
  · exact half _ d.hbc.pr

def leftIDs (xs : List (Word I)) (A : Support I) (e : Nat) :=
  (largeIDs xs (tag A) e).map Prod.fst

theorem left_len (ls : List I) (full : ∀ i, i ∈ ls) (nx : xs.Nodup)
    (A : Support I) (e : Nat) :
    (leftIDs xs A e).length ≤ 2^ls.length / 2^e := by
  rw [leftIDs,List.length_map]
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    (Nat.le_trans (large_count xs nx _ e) (cube_size ls full xs nx))

theorem left_mem {A : Support I} {e : Nat} {x : Word I} (mx : x ∈ xs)
    (h : Big xs (tag A) e x) : A x ∈ leftIDs xs A e :=
  List.mem_map.mpr ⟨tag A x,large_covers mx h,rfl⟩

theorem eight_bound [DecidableEq I] (nd : ls.Nodup)
    (full : ∀ i, i ∈ ls) (nx : xs.Nodup) (se : Sensitive F) (rf : RectFree F z.r)
    (h : Arithmetic z ls.length) (d : Data ls F xs z) :
    xs.length < 8*z.s + 4096^z.t*z.m := by
  let ts := conditions d
  let ys := select xs (Common ts)
  have sub : ys.Sublist xs := List.filter_sublist
  have use : ∀ p ∈ ts, ∀ y ∈ ys, p y := fun p hp _ hy => (sel_mem.mp hy).2 p hp
  have ab : Cap ys (union d.a d.b) (B z ls.length) :=
    halves_cap nd full nx d.hab.tl d.hab.tr d.hab.pl.mix d.hab.pr.mix rf h.size sub
      (use _ (by simp [ts,conditions])) (use _ (by simp [ts,conditions]))
  have ac : Cap ys (union d.a d.c) (B z ls.length) :=
    halves_cap nd full nx d.hac.tl d.hac.tr d.hac.pl.mix d.hac.pr.mix rf h.size sub
      (use _ (by simp [ts,conditions])) (use _ (by simp [ts,conditions]))
  have bc : Cap ys (union d.b d.c) (B z ls.length) :=
    halves_cap nd full nx d.hbc.tl d.hbc.tr d.hbc.pl.mix d.hbc.pr.mix rf h.size sub
      (use _ (by simp [ts,conditions])) (use _ (by simp [ts,conditions]))
  have cv : Covers d.a d.b ys (leftIDs xs d.a z.e) (leftIDs xs d.b z.e) :=
    ⟨fun y hy => left_mem (sub.subset hy) (use _ (by simp [ts,conditions]) y hy),
     fun y hy => left_mem (sub.subset hy) (use _ (by simp [ts,conditions]) y hy)⟩
  have small : ys.length < 4096^z.t*z.m := by
    apply Nat.lt_of_not_ge
    intro mass
    have bound := partition_count ls nd full h.pos ys d.a d.b d.c (B z ls.length)
      (apart_sub d.ab sub) (apart_sub d.ac sub) (apart_sub d.bc sub)
      ab ac bc z.m z.t h.mp h.ball _ _ cv mass
    have le := Nat.mul_le_mul (left_len ls full nx d.a z.e) (left_len ls full nx d.b z.e)
    have high := Nat.mul_le_mul_right (B z ls.length) (Nat.mul_le_mul_left (512^z.t) le)
    exact Nat.not_le_of_gt h.impossible (Nat.le_trans (Nat.mul_le_mul_left _ mass)
      (Nat.le_trans bound high))
  have len : xs.length ≤ ys.length + 8*z.s := retain nd full nx se h d
  omega

#print axioms retain
#print axioms eight_bound

end
end Phase6B.Signature

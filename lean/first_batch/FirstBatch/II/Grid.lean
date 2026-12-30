import FirstBatch.II.Examples
import FirstBatch.II.Canonical
import Mathlib.Data.Nat.GCD.Basic

/-!
# Further details of §§1.1 and 4

Count actual legal query words, in addition to counting paths.
The inverse algorithm preserves coprimality when started in lowest terms.
-/

namespace FirstBatch.II

theorem inverse_coprime {p q : ℕ} (h : p.Coprime q) (hp : 0 < p) (hq : p ≤ q) :
    (p = q → p = 1) ∧
    (2*p ≤ q → p ≤ q-p ∧ q-p < q ∧ p.Coprime (q-p)) ∧
    (q < 2*p → p < q → 0 < 2*p-q ∧ 2*p-q ≤ p ∧ (2*p-q).Coprime p) := by
  refine ⟨?_,fun h2 => ⟨by omega,by omega,(Nat.coprime_sub_self_right hq).mpr h⟩,
    fun h2 h3 => ⟨by omega,by omega,?_⟩⟩
  · rintro rfl
    simpa using h
  · rw [show 2*p-q = p-(q-p) by omega, Nat.coprime_self_sub_left (by omega : q-p ≤ p)]
    exact ((Nat.coprime_sub_self_right hq).mpr h).symm

theorem Head.word {a : Bool} {u v : List Bool} (h : Head a u) (g : Head a v)
    (e : u.length = v.length) : u = v := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  simp at e
  rw [e]

theorem Mark.word {i : Nat} {u v : List Bool} (h : Mark u i) (g : Mark v i)
    (e : u.length = v.length) : u = v := by
  obtain ⟨j,rfl⟩ := h
  obtain ⟨k,rfl⟩ := g
  simp at e
  rw [e]

variable {X Y I : Type}

theorem track_ext {u v : Track X} (a : flags u = flags v) (b : payload u = payload v) :
    u = v :=
  (List.zip_of_prod a b).trans (List.zip_of_prod (xs := v) rfl rfl).symm

def Layer.Unambiguous (L : Layer X Y) : Prop :=
  ∀ y z p s, L.right y → L.right z → L.pm y p → L.pm z p → L.sm y s → L.sm z s → y = z

theorem seed_unambiguous (i : ℕ) : (seeds i).blockL.Unambiguous := by
  intro y z p s hy hz a b c d
  have e := ((seeds i).blockL.lenR _ hy).trans ((seeds i).blockL.lenR _ hz).symm
  apply track_ext (Head.word hy.1 hz.1 (by simpa [flags] using e))
  apply track_ext (Head.word a b (by simpa [fresh,flags,payload] using e))
  exact Mark.word c d (by simpa [old,payload] using e)

theorem Layer.Unambiguous.join {L R : Layer X Y}
    (h : L.Unambiguous) (g : R.Unambiguous) : (L.join R).Unambiguous := by
  intro y z p s hy hz a b c d
  have f := h _ _ _ _ hy.1 hz.1 a.1 b.1 c.1 d.1
  have k := g _ _ _ _ hy.2 hz.2 a.2 b.2 c.2 d.2
  exact (List.take_append_drop L.len y).symm.trans (by rw [f,k,List.take_append_drop])

theorem grid_unambiguous (r m : ℕ) : (grid r m).Unambiguous := by
  induction m with
  | zero => exact seed_unambiguous r
  | succ m ih => exact (seed_unambiguous r).join ih

theorem count_queries {F : I → Chart X Y} (hs : Separated F) (i : I)
    (h : ∀ u v p, (F i).right u → (F i).right v → (F i).trace u p →
      (F i).trace v p → u = v)
    {x : Word X (F i).len} (hx : (F i).left x.val) (hc : (F i).paint x.val = fun _ => false) :
    Nat.card {y // ∃ b, wordTask F (F i).len x y b} = Nat.card (F i).net.Path := by
  let Q := {y // ∃ b, wordTask F (F i).len x y b}
  have onto : ∀ p : (F i).net.Path, ∃ y : Q, (F i).right y.val.val ∧ (F i).trace y.val.val p := by
    intro p
    obtain ⟨y,hy,k⟩ := (F i).ontoR p
    have g : (F i).net.Mono ((F i).paint x.val) p false := by
      rw [hc]
      exact Net.mono_const _ _ _
    exact ⟨⟨⟨y,(F i).lenR _ hy⟩,false,i,⟨hx,hy⟩,p,k,g⟩,hy,k⟩
  choose f hf using onto
  have bij : Function.Bijective f := by
    constructor
    · intro p q e
      have a := (hf p).2
      rw [e] at a
      exact (F i).unique _ _ _ a (hf q).2
    · rintro ⟨y,b,j,⟨gx,gy⟩,p,k,_⟩
      cases hs.1 i j _ hx gx
      exact ⟨p,Subtype.ext (Subtype.ext (h _ _ p (hf p).1 gy (hf p).2 k))⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm

/-- The actual legal column strings for the all-zero coloring of the r by r grid. -/
theorem square_query_words {r : ℕ} (hr : 0 < r) :
    let i := Blocks.many (r-1) (r-1)
    ∃ x : Word square.X (square.width i), (square.F i).left x.val ∧
      (square.F i).paint x.val = (fun _ => false) ∧
      Nat.card {y // ∃ b, square.task (square.width i) x y b} = r^(r+1) := by
  intro i
  obtain ⟨x,hx,hc⟩ := (square.F i).ontoL (fun _ => false)
  let z : Word square.X (square.width i) := ⟨x,(square.F i).lenL _ hx⟩
  refine ⟨z,hx,hc, (count_queries (x := z) square.sep i ?_ hx hc).trans (square_queries hr).2⟩
  intro u v p h g j k
  exact grid_unambiguous (r-1) (r-1) u v (some p.1) p.2 h g j.1 k.1 j.2 k.2

end FirstBatch.II

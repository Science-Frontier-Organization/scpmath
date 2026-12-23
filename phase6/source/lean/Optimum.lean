import History

/- The integer lower bound for the logical cost scale of the SI optimum.
   Network construction and elementary asymptotics are separate obligations. -/
namespace Phase6B.Optimum
open Classical Phase6B.Semantic Phase6B.Visits Phase6B.LocalPrice
     Phase6B.History Phase6B.Charges
noncomputable section
variable {A B Q : Type}

def Compatible (G : Program Q B) (R : B) :=
  ∀ {t u x y v}, Reach G t u → G.edge u x y (t x y) v →
    ∀ K, Closed t R K → K x ∧ K y

theorem compatible_iff (G : Program Q B) (R : B) :
    Compatible G R ↔ PrefixSI G R := by
  rw [prefix_equivalence]
  constructor
  · intro h t u x y z v r e K cl
    apply Classical.byContradiction
    intro bad
    let t' := fun a b => if K a ∧ K b then t a b else z
    have cl' : Closed t' R K :=
      ⟨cl.1,fun a b ha hb => by simpa only [t',if_pos (And.intro ha hb)] using cl.2 a b ha hb⟩
    have r' : Reach G t' u := by
      clear e
      induction r with
      | root => exact .root
      | @step i j a b before step ih =>
        have both := h before step _ cl
        apply Reach.step (x:=a) (y:=b) ih
        rw [show t' a b=t a b from if_pos both]
        exact step
    have step : G.edge u x y (t' x y) v := by
      rw [show t' x y=z from if_neg bad]
      exact e
    exact bad (h r' step _ cl')
  · intro h _ _ _ _ _ r e
    exact h r e

theorem optimal [DecidableEq A] {G : Program Q B} {g : A → A → A} {s z : A} {R T : B}
    {C K : Nat} {U : Block A} {W : List (Block A)}
    (ok : Compatible G R) (sf : Sound G R T) (cp : Complete G R T)
    (ne : R ≠ T) (ns : s ≠ z) (gen : Generates g s z)
    (states : List Q) (base : List A) (labels : List B)
    (sc : ∀ q, q ∈ states) (bc : ∀ a, a ≠ s → a ≠ z → a ∈ base)
    (nb : base.Nodup) (nl : labels.Nodup)
    (sb : s ∉ base) (zb : z ∉ base) (rs : R ∉ labels) (ts : T ∉ labels)
    (frame : Frame g s z base C U W) (pc : 0 < C)
    (hb : U.w ≤ base.length) (enough : base.length ≤ labels.length)
    (room : 2^(64*C)*base.length ≤ labels.length-base.length)
    (gain : 4*2^(64*C)*K*U.w ≤ labels.length-base.length) :
    K^U.w ≤ states.length := by
  have si : SI G R := (prefix_equivalence G R).mp ((compatible_iff G R).mp ok)
  have prop := facts frame.1
  let init : A → B := fun a => if a = s then R else T
  have oo (a : A) (ha : a ∉ base) : a=s ∨ a=z := by
    by_cases e : a=s
    · exact .inl e
    · exact .inr (Classical.byContradiction (fun h' => ha (bc _ e h')))
  have off : ∀ a, a ∉ base → init a ∉ labels := by
    intro a _
    dsimp [init]
    split <;> assumption
  have di : ∀ a, a ∉ base → ∀ b, b ∉ base → init a = init b → a=b := by
    intro a ha b hb hab
    rcases oo a ha with rfl | rfl <;> rcases oo b hb with rfl | rfl <;>
      simp [init,Ne.symm ns,ne,Ne.symm ne] at hab ⊢
  let D := assign base labels init
  apply rate hb enough gain (show W.length ≤ 2*U.w by omega)
  rw [← assign_len base labels init]
  apply budget (T:=T) (G:=G) (g:=g) si states base labels D W bc nb
    (assign_nd _ _ _ nb nl) _ prop.2.2.1 pc room
  · intro f hf
    have fi := all_inj hf nb nl off di
    have fs : f s = R := (off_assign hf sb).trans (if_pos rfl)
    have fz : f z = T := (off_assign hf zb).trans (if_neg ns.symm)
    obtain ⟨t',lt,ge⟩ := some_lift gen fi
    rw [fs] at lt
    rw [fs,fz] at ge
    exact account pc frame sc sb zb si (by rw [fz]; exact sf) lt fi
      (by rw [fz]; exact ne) (cp _ ge)
  · intro f hf
    exact ⟨all_inj hf nb nl off di,(off_assign hf sb).trans (if_pos rfl),
      (off_assign hf zb).trans (if_neg ns.symm),fun _ h' => assign_range hf nb h'⟩

#print axioms compatible_iff
#print axioms optimal

end
end Phase6B.Optimum

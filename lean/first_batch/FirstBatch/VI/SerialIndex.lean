import FirstBatch.VI.SerialDescription

/-! Each natural number is written as k one symbols followed by one zero.
The output alphabet is Bool, independent of the circuit or its size. -/
namespace FirstBatch.VI.Serial
open FirstBatch.Circuits Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Network Sweep

noncomputable section

def chunk (a : ℕ) : List Bool := List.replicate a true ++ [false]

def encode (w : List ℕ) : List Bool := w.flatMap chunk

def bump : List ℕ → List ℕ
  | [] => []
  | a::w => (a+1)::w

def decode : List Bool → List ℕ
  | [] => []
  | false::t => 0 :: decode t
  | true::t => bump (decode t)

@[simp] theorem decode_chunk (a t) : decode (chunk a ++ t) = a::decode t := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show chunk (a+1) = true::chunk a by simp [chunk,List.replicate_succ]]
    simp only [List.cons_append,decode,ih,bump]

@[simp] theorem decode_encode (w) : decode (encode w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change decode (chunk a ++ encode w) = _
    rw [decode_chunk,ih]

theorem encode_bound {w : List ℕ} {b : ℕ} (h : ∀ v ∈ w, v ≤ b) :
    (encode w).length ≤ (b+1)*w.length := by
  induction w with
  | nil => simp [encode]
  | cons a w ih =>
    have ha := h a List.mem_cons_self
    have hw := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    change (chunk a ++ encode w).length ≤ _
    rw [List.length_append,List.length_cons,Nat.mul_succ]
    simp only [chunk,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega

def data (d : ℕ) (C : Net) := encode (words d C)

theorem at_data (d C i) (h : i < count d C.slots) :
    (decode (data d C))[i]? = some (entry d C i) := by
  simp [data,words,List.getElem?_eq_getElem,h]

theorem semantics {n} (x : Tape n) (d C) :
    run (decode (data d C)) x = C.eval x d 0 0 := by
  simp [data]

theorem division {f g} (u : LogMap f) (v : LogMap g) :
    LogMap (fun n => f n / g n) :=
  u.combine (W:=Nat.div) v (fun a b => a.div b)

theorem remainder {f g} (u : LogMap f) (v : LogMap g) :
    LogMap (fun n => f n % g n) :=
  u.combine (W:=Nat.mod) v (fun a b => a.mod b)

variable {C : ℕ → Net} {f g h j : ℕ → ℕ}

theorem log_cell (c : Generated C) (u : LogMap f) (v : LogMap g)
    (w : LogMap h) (y : LogMap j) :
    LogMap (fun n => cell (C (f n)) (g n) (h n) (j n)) := by
  have field (a : Field) := (Keys.direct_iff _).mp (c.direct (.field a)) u v w (LogMap.const 0)
  have src := (Keys.direct_iff _).mp (c.direct .source) u v w (y.sub (LogMap.const 7))
  unfold cell
  exact y.select (.const 1) (field .kind)
    (y.select (.const 2) (field .arity)
    (y.select (.const 3) (field .wire)
    (y.select (.const 4) (field (.value false false))
    (y.select (.const 5) (field (.value false true))
    (y.select (.const 6) (field (.value true false))
    (y.select (.const 7) (field (.value true true)) src))))))

theorem log_entry (c : Generated C) (d : ℕ) (u : LogMap f) (v : LogMap g) :
    LogMap (fun n => entry d (C (f n)) (g n)) := by
  have s := c.slots.comp u
  have wid := s.add (.const 9)
  have t := v.sub (.const 3)
  have a := division t wid
  exact v.select (.const 1) (.const d)
    (v.select (.const 2) (c.inputs.comp u)
    (v.select (.const 3) s
      (log_cell c u (division a s) (remainder a s) (remainder t wid))))

theorem log_count (c : Generated C) (d : ℕ) :
    LogMap (fun n => count d (C n).slots) :=
  (LogMap.const 3).add ((c.slots.add (.const 9)).mul (c.slots.mul (.const (d+1))))

/-- Zero means end-of-stream. A positive response v+1 requests a run
of v one symbols followed by one zero. -/
def request (w : ℕ → List ℕ) (n i : ℕ) :=
  if i < (w n).length then atWord (w n) i + 1 else 0

def address (w : ℕ → List ℕ) (m : ℕ) := request w (Keys.fst m) (Keys.snd m)

@[simp] theorem address_pair (w n i) : address w (Keys.pair n i) = request w n i := by
  simp [address]

theorem log_address (c : Generated C) (d : ℕ) :
    LogMap (address (fun n => words d (C n))) := by
  have gen := Keys.second.select ((log_count c d).comp Keys.first)
    ((log_entry c d Keys.first Keys.second).add (.const 1)) (.const 0)
  refine Eq.mp (congrArg LogMap (funext ?_)) gen
  intro n
  simp only [address,request,word_count]
  split_ifs with h
  · rw [at_entry h]
  · rfl

lemma pair_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) : Keys.pair n i ≤ Keys.pair n j :=
  Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_left h n) 2) _

theorem stream_poly {w : ℕ → List ℕ} (len : LogMap (fun n => (w n).length))
    (idx : LogMap (address w)) : Poly (fun n => (encode (w n)).length) := by
  obtain ⟨e,b⟩ := idx.poly
  have maxarg := Keys.encode LogMap.identity len
  have bound := ((((maxarg.add (.const 2)).power e).add (.const 1)).mul len).poly
  apply bound.mono
  intro n
  apply encode_bound
  intro v hv
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hv
  have u := b (Keys.pair n i)
  rw [address_pair,request,if_pos hi,atWord,List.getElem?_eq_getElem hi,
    Option.getD_some,e] at u
  exact (Nat.le_succ v).trans (u.trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (pair_mono n hi.le) _) _))

theorem sizes (c : Generated C) (d : ℕ) :
    Poly (fun n => (words d (C n)).length) ∧ Poly (fun n => (data d (C n)).length) := by
  have len : LogMap (fun n => (words d (C n)).length) := by
    simp only [word_count]
    exact log_count c d
  exact ⟨len.poly,stream_poly len (log_address c d)⟩

end
end FirstBatch.VI.Serial

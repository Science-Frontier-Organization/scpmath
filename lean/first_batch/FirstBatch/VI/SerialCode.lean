import FirstBatch.VI.SerialFetch

/-! The output channel has two write ports. A send on port 0 or 1
appends that bit and receives the same acknowledgement (false).
The existing counter compiler logs exactly these port addresses. The
length register counts the two endmarkers as well as the n unary cells.
The code first subtracts two, also for the empty input. -/
namespace FirstBatch.VI.Serial
open FirstBatch.Circuits Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Network Sweep

def port (n : ℕ) (b : Bool) : Fin (n+2) :=
  ⟨b.toNat,by cases b <;> simp⟩

def ack (n : ℕ) : Tape (n+2) := fun _ => false

namespace Fetch
open Counter Function

def send (b : Bool) := Code.seq (literal 4 b.toNat) (.query 4)
def ones := Code.loop 1 (.seq (.dec 1) (send true))
def write := Code.seq (.dec 1) (.seq ones (send false))

variable {A : Loop} (S : Spec A) {n k i a : ℕ} {r : Counter.R}

def body := Code.seq write (.seq (.inc 3) (routine S))
def cycle := Code.loop 1 (body S)
def start := Code.seq (.dec 0) (.dec 0)
def code := Code.seq start (.seq (routine S) (.seq (cycle S) (.inc 1)))

theorem code_det : (code S).det = true := by
  simp [code,start,cycle,body,write,ones,send,Code.det]

theorem send_exec (b : Bool) (hk : 1 < k) (h : r 4 = 0) :
    Exec k (ack n) (send b) r r [port n b] := by
  have u : b.toNat < k := by cases b <;> simp <;> omega
  have q := Exec.query (k:=k) (x:=ack n) (update r 4 b.toNat) 4
  have e : bits (ack n) b.toNat = false := by unfold bits; split <;> rfl
  have z : update r 4 0 = r := by simpa only [h] using update_eq_self 4 r
  rw [update_self,e,Bool.toNat_false,update_idem,z,ask,dif_pos (show b.toNat < n+2 from (port n b).isLt)] at q
  exact (exec_literal r 4 u).before q

theorem dec_state (h : Holds n i (a+1) r) :
    Holds n i a (update r 1 (r 1 - 1)) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact h.size
  · rw [update_self,h.state,Nat.add_sub_cancel]
  · exact h.index
  · exact h.blank

theorem ones_exec (hk : 1 < k) (h : Holds n i a r) :
    ∃ s, Exec k (ack n) ones r s ((List.replicate a true).map (port n)) ∧
      Holds n i 0 s := by
  induction a generalizing r with
  | zero => exact ⟨r,.stop h.state,h⟩
  | succ a ih =>
    have l := dec_state h
    obtain ⟨s,t,u⟩ := ih l
    refine ⟨s,?_,u⟩
    rw [List.replicate_succ,List.map_cons]
    exact .step (by rw [h.state];omega) ((Exec.dec r 1).before
      (send_exec true hk l.blank)) t

theorem write_exec (hk : 1 < k) (h : Holds n i (a+1) r) :
    ∃ s, Exec k (ack n) write r s ((chunk a).map (port n)) ∧ Holds n i 0 s := by
  obtain ⟨s,t,u⟩ := ones_exec hk (dec_state h)
  refine ⟨s,?_,u⟩
  rw [chunk,List.map_append]
  exact (Exec.dec r 1).before (t.seq (send_exec false hk u.blank))

theorem inc_index (h : Holds n i 0 r) :
    Holds n (i+1) 0 (update r 3 (r 3 + 1)) := by
  refine ⟨h.size,h.state,?_,h.blank⟩
  rw [update_self,h.index]

variable {w : ℕ → List ℕ}

theorem again (h : ∀ m, A.Run m 0 (address w m)) (hk : Room S n (w n).length k)
    (hi : i < (w n).length) (hr : Holds n i ((w n)[i]+1) r) :
    ∃ s, Exec k (ack n) (body S) r s ((chunk (w n)[i]).map (port n)) ∧
      Holds n (i+1) (request w n (i+1)) s := by
  obtain ⟨s,t,u⟩ := write_exec hk.one hr
  have v := h (Keys.pair n (i+1))
  rw [address_pair] at v
  obtain ⟨z,q,l⟩ := computes (x:=ack n) S hk hi (inc_index u) v
  have fit : s 3 + 1 < k := by rw [u.index]; exact Nat.lt_of_le_of_lt hi hk.width
  exact ⟨z,t.after ((Exec.inc s 3 fit).before q),l⟩

theorem loop_exec (h : ∀ m, A.Run m 0 (address w m)) (hk : Room S n (w n).length k)
    (hr : Holds n i (request w n i) r) (m : ℕ) (e : i+m = (w n).length) :
    ∃ s, Exec k (ack n) (cycle S) r s ((encode ((w n).drop i)).map (port n)) ∧
      s 1 = 0 := by
  induction m generalizing i r with
  | zero =>
    have a : (w n).length ≤ i := by omega
    rw [request,if_neg (not_lt.mpr a)] at hr
    rw [List.drop_eq_nil_of_le a]
    exact ⟨r,.stop hr.state,hr.state⟩
  | succ m ih =>
    have hi : i < (w n).length := by omega
    rw [request,if_pos hi,atWord,List.getElem?_eq_getElem hi,Option.getD_some] at hr
    obtain ⟨s,t,u⟩ := again S h hk hi hr
    obtain ⟨z,v,q⟩ := ih u (by omega)
    refine ⟨z,?_,q⟩
    rw [List.drop_eq_getElem_cons hi,encode,List.flatMap_cons,List.map_append]
    exact .step (by rw [hr.state];omega) t v

theorem start_exec (k n : ℕ) : Exec k (ack n) start (init (n+2)) (init n) [] := by
  have e := (Exec.dec (k:=k) (x:=ack n) (init (n+2)) 0).before
    (Exec.dec (update (init (n+2)) 0 (init (n+2) 0 - 1)) 0)
  simpa only [init,update_self,update_idem,Nat.add_sub_cancel] using e

theorem print_exec (h : ∀ m, A.Run m 0 (address w m)) (hk : Room S n (w n).length k) :
    Accept (code S) k (ack n) ((encode (w n)).map (port n)) := by
  have v := h (Keys.pair n 0)
  rw [address_pair] at v
  have ini : Holds n 0 0 (init n) := by constructor <;> simp [init]
  obtain ⟨r,t,u⟩ := computes (x:=ack n) S hk (Nat.zero_le _) ini v
  obtain ⟨s,l,e⟩ := loop_exec S h hk u _ (Nat.zero_add _)
  rw [List.drop_zero] at l
  have fit : s 1 + 1 < k := by rw [e]; exact hk.one
  exact ⟨_,(start_exec k n).before (t.before (l.after (.inc s 1 fit))),
    by rw [update_self];omega⟩

end Fetch
end FirstBatch.VI.Serial

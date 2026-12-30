import FirstBatch.V.AfterTrials
import FirstBatch.V.AfterSeeds

namespace FirstBatch.V
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {α : Type*} [MeasurableSpace α]

open Real
open scoped ProbabilityTheory unitInterval Classical ENNReal
namespace Retry.After


/-! The realized trial string, including all Bernoulli indicators
AFTER the first success, has its exact intended conditional law. -/

abbrev Series := ℕ × Bits

def trace (q : I) (w : Tape) : Series := (firstTime q w,rawBits q w)

def simulateBits (q : I) (x : ℕ × Tape) : Series := (x.1,bits q x.1 x.2)

theorem trace_meas (q : I) : Measurable (trace q) :=
  (first_law q).measurable.prodMk (raw_meas q)

theorem sim_meas (q : I) : Measurable (simulateBits q) :=
  measurable_fst.prodMk (bits_meas measurable_const measurable_fst measurable_snd)

theorem simulate_law (q : I) :
    MeasurePreserving (simulateBits q) ((geo q).prod randomTape) (randomTape.map (trace q)) := by
  have h := (first_law q).prod (MeasurePreserving.id randomTape)
  have e : simulateBits q ∘ Prod.map (firstTime q) (id : Tape → Tape) =
      trace q ∘ resampleAtFirst q := by
    funext p
    exact Prod.ext ((first_stitch q _ p).mpr rfl).symm (raw_stitch q _ p rfl).symm
  refine ⟨sim_meas q,?_⟩
  rw [← h.map_eq, Measure.map_map (sim_meas q) h.measurable,e,
    ← Measure.map_map (trace_meas q) (resample_law q).measurable,(resample_law q).map_eq]

def answer (x : Draw) : Bits :=
  bits x.1.1.1 x.1.2 (split x.2).2

def strip (x : Draw) : UnitDraw := (x.1,x.2 0)
def history : Space → History := stream strip

lemma strip_meas : Measurable strip :=
  measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)

lemma answer_meas : Measurable answer :=
  bits_meas measurable_fst.fst.fst measurable_fst.snd (split_law.measurable.comp measurable_snd).snd

theorem history_law (P : Measure Latent) [IsProbabilityMeasure P] :
    MeasurePreserving history (law P) (experiment geoKernel P) :=
  stream_law ((MeasurePreserving.id (joint geoKernel P)).prod (coord volume 0))

/-- First entry is the policy randomizer. It is independent of both
the geometric arrival and the complete series of trial indicators. -/
def packet (q : I) (x : ℕ × Tape) : I × Series := (x.2 0,simulateBits q (x.1,(split x.2).2))

theorem packet_law (q : I) :
    MeasurePreserving (packet q) ((geo q).prod randomTape)
      ((volume : Measure I).prod (randomTape.map (trace q))) := by
  have ha := (MeasurePreserving.id (geo q)).prod split_law
  have hb := (measurePreserving_prodAssoc (geo q) (volume : Measure I) randomTape).symm
  have hc := (Measure.measurePreserving_swap (μ:=geo q) (ν:=(volume : Measure I))).prod
    (MeasurePreserving.id randomTape)
  have hd := measurePreserving_prodAssoc (volume : Measure I) (geo q) randomTape
  exact ((MeasurePreserving.id volume).prod (simulate_law q)).comp
    (hd.comp (hc.comp (hb.comp ha)))

theorem trial_coins (q : I) :
    iIndepFun (fun (i : ℕ) (w : Tape) => rawBits q w i) randomTape ∧
    ∀ i, randomTape.real {w | rawBits q w i = true} = q := by
  refine ⟨(indep volume).comp (fun _ => coinAt q)
    (fun _ => coin_meas measurable_const measurable_id),fun i => ?_⟩
  have e : {w | rawBits q w i = true} = (fun w : Tape => w i) ⁻¹' success q := by
    ext w
    simp [rawBits,coinAt]
  rw [e,push_prob (coord volume i) (meas_success _),prob_success]

#print axioms packet_law
#print axioms trial_coins
#print axioms history_law

end Retry.After

end
end FirstBatch.V

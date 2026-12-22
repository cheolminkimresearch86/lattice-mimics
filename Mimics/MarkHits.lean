module

public import Mimics.MarkProduct
public import Mimics.PatternScore

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {T : Finset Slot} {χ : ℤ → ℝ}


abbrev LabSpace := Counts × Deck
def ensemble (P : Measure Counts) (μ : ProbabilityMeasure Deck) := P.prod (μ : Measure Deck)
instance prob_ensemble [IsProbabilityMeasure P] (μ : ProbabilityMeasure Deck) :
    IsProbabilityMeasure (ensemble P μ) := by unfold ensemble;infer_instance

structure ProbCut (χ : ℤ → ℝ) : Prop where
  pos : ∀ j, 0 < χ j
  cap : ∀ j, χ j ≤ 1
  summ : Summable χ

def live (T : Finset Slot) := {N : Counts | ∀ l ∈ T, l.2 < N l.1}
def pass (χ : ℤ → ℝ) (T : Finset Slot) :=
  {x : Deck | ∀ l ∈ T, (x l : ℝ) ≤ χ l.1}
def keep (χ : ℤ → ℝ) (w : LabSpace) : Set Slot :=
  {l | l.2 < w.1 l.1 ∧ (w.2 l:ℝ) ≤ χ l.1}

theorem live_meas (T : Finset Slot) : MeasurableSet (live T) := by
  simp only [live,Set.ofPred_forall]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (measurable_pi_apply _)

theorem pass_meas (χ : ℤ → ℝ) (T : Finset Slot) : MeasurableSet (pass χ T) := by
  simp only [pass,Set.ofPred_forall]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_subtype_coe.comp (measurable_pi_apply _)) measurable_const

theorem pass_prob (hμ : Fair μ) (hc : ProbCut χ) (T : Finset Slot) :
    (μ : Measure Deck) (pass χ T) = ∏ l ∈ T, ENNReal.ofReal (χ l.1) := by
  let b (l : T) : unitInterval := ⟨χ l.val.1,(hc.pos _).le,hc.cap _⟩
  let A : Set (T → unitInterval) := Set.univ.pi (fun l => Set.Iic (b l))
  have hm : MeasurableSet A := MeasurableSet.univ_pi (fun _ => measurableSet_Iic)
  have he : pass χ T = showMarks T ⁻¹' A := by
    ext x
    change (∀ l ∈ T, (x l:ℝ) ≤ χ l.1) ↔ ∀ l ∈ (Set.univ : Set T), x l.val ≤ b l
    exact ⟨fun h l _ => h _ l.property,fun h l hl => h ⟨l,hl⟩ trivial⟩
  have h := congrArg (fun ν : ProbabilityMeasure (T → unitInterval) => (ν : Measure _) A) (hμ T)
  change ((μ : Measure Deck).map (showMarks T)) A =
    Measure.pi (fun _ : T => (volume : Measure unitInterval)) A at h
  rw [Measure.map_apply (show_cont T).measurable hm,←he] at h
  unfold A at h
  rw [Measure.pi_pi] at h
  simp only [unitInterval.volume_Iic,b] at h
  rwa [prod_subtype T (fun _ => Iff.rfl)]

theorem keep_event (χ : ℤ → ℝ) (T : Finset Slot) :
    {w | (T : Set Slot) ⊆ keep χ w} = (live T) ×ˢ (pass χ T) := by
  ext w
  change (∀ ⦃l⦄, l ∈ T → l.2 < w.1 l.1 ∧ (w.2 l:ℝ) ≤ χ l.1) ↔ _
  simp [live,pass,forall_and]

theorem keep_prob (P : Measure Counts) (hμ : Fair μ) (hc : ProbCut χ) (T : Finset Slot) :
    ensemble P μ {w | (T : Set Slot) ⊆ keep χ w} =
      P (live T) * ∏ l ∈ T, ENNReal.ofReal (χ l.1) := by
  rw [keep_event,ensemble,Measure.prod_prod,pass_prob hμ hc]

theorem keep_meas (χ : ℤ → ℝ) (l : Slot) : MeasurableSet {w | l ∈ keep χ w} := by
  have h := keep_event χ {l}
  simp only [coe_singleton,Set.singleton_subset_iff] at h
  exact h.symm ▸ (live_meas {l}).prod (pass_meas χ {l})

end Mimics.Pattern

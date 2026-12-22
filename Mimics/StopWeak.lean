module

public import Mimics.StopReturn
public import Mathlib.MeasureTheory.Integral.Regular

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Work2.Model Filter Topology
open scoped ENNReal
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {ν : Measure ℝ} {J : Measure Joint}
open Pattern
variable {μ : ProbabilityMeasure Deck} {N n m k : ℕ} {I S T : Finset ℤ} {D : Finset Slot}
variable {v : ℕ → ℤ → ℝ} {χ : ℤ → ℝ} {A : ℕ → Finset (Finset ℤ)}

abbrev Families := ℕ → ℕ → Finset (Finset ℤ)

def stopped (P : Measure Counts) (μ : ProbabilityMeasure Deck) (v : ℕ → ℤ → ℝ)
    (A : ℕ → Finset (Finset ℤ)) (N : ℕ) :=
  (ensemble P μ).map (census ∘ returned v A N)

theorem stop_meas : Measurable (census ∘ returned v A N) :=
  (measurable_of_countable census).comp returned_meas

instance stop_prob [IsProbabilityMeasure P] : IsProbabilityMeasure (stopped P μ v A N) :=
  (Measure.isProbabilityMeasure_map_iff stop_meas.aemeasurable).mpr inferInstance

theorem recover_stop [IsProbabilityMeasure P] (hb : BoundedMeans P) (hμ : Fair μ)
    (hv : Expanding v) (G : Families) :
    ∀ᵐ w ∂ensemble P μ, Tendsto (fun N => census (returned v (G N) N w)) atTop (𝓝 w.1) := by
  filter_upwards [marks hb hμ hv] with w hw
  have ht : Tendsto (fun N => timeAt v (G N) N w) atTop atTop :=
    tendsto_atTop_mono (fun N => (mem_Icc.mp (evaluation_time w)).1) tendsto_id
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (hw.2.2 {i})] with n hn
  exact (hn i (mem_singleton_self _)).symm

theorem bounded_int {f : Counts → ℝ} (hf : Continuous f) (hn : 0 ≤ f) (hl : f ≤ 1)
    (Q : Measure Counts) [IsFiniteMeasure Q] : Integrable f Q :=
  (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hn x)];exact hl x)

theorem stop_limit [IsProbabilityMeasure P] (hb : BoundedMeans P) (hμ : Fair μ)
    (hv : Expanding v) (G : Families) {f : Counts → ℝ} (hf : Continuous f)
    (hn : 0 ≤ f) (hl : f ≤ 1) :
    Tendsto (fun N => ∫ X, f X ∂stopped P μ v (G N) N) atTop (𝓝 (∫ X, f X ∂P)) := by
  have he : (∫ w, f w.1 ∂ensemble P μ) = ∫ X, f X ∂P := by
    rw [←integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,ensemble,
      Measure.map_fst_prod,measure_univ,one_smul]
  rw [←he]
  simp_rw [stopped,integral_map stop_meas.aemeasurable hf.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun _ => (hf.measurable.comp stop_meas).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun w => ?_) ?_
  · rw [Real.norm_of_nonneg (hn _)];exact hl _
  · filter_upwards [recover_stop hb hμ hv G] with w hw
    exact (hf.tendsto _).comp hw

theorem continuous_domination [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ f : Counts → ℝ, Continuous f → 0 ≤ f → f ≤ 1 →
      (∫ X, f X ∂P) ≤ ∫ X, f X ∂Q) : P ≤ Q := by
  apply Measure.le_iff.mpr
  intro s _
  rw [s.measure_eq_iInf_isOpen Q]
  refine le_iInf fun U => le_iInf fun hs => le_iInf fun hu => (measure_mono hs).trans ?_
  rw [hu.measurableSet.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top P U)]
  refine iSup_le fun K => iSup_le fun hk => iSup_le fun hc => ?_
  obtain ⟨f,h0,h1,hr⟩ := exists_continuous_zero_one_of_isClosed hu.isClosed_compl hc
    (Set.disjoint_compl_left_iff_subset.mpr hk)
  have hn : 0 ≤ (f : Counts → ℝ) := fun x => (hr x).1
  have hl : (f : Counts → ℝ) ≤ 1 := fun x => (hr x).2
  apply ((bounded_int f.continuous hn hl P).measure_le_integral
    (Eventually.of_forall hn) (fun x hx => (h1 hx).ge)).trans
  apply (ENNReal.ofReal_le_ofReal (h f f.continuous hn hl)).trans
  exact integral_le_measure (fun x _ => hl x) (fun x hx => (h0 hx).le)

end Mimics.Endpoint

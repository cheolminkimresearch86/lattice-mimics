module

public import Mimics.WindowDistance

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {I D E S W V : Finset ℤ} {A : Finset (Finset ℤ)}
variable {U g χ F : ℤ → ℝ} {u : Finset ℤ → ℤ → ℝ}

variable {a θ B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}

def Reads (I : Finset ℤ) (D : Set Counts) :=
  ∀ N M : Counts, (∀ i ∈ I, N i = M i) → (N ∈ D ↔ M ∈ D)

theorem recover [IsProbabilityMeasure P] (hm : BoundedMeans P) (hμ : Fair μ)
    {v : ℕ → ℤ → ℝ} (hv : ∀ n, ProbCut (v n))
    (hf : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 1)) (S : Finset ℤ) :
    ∀ᵐ w ∂ensemble P μ, ∀ᶠ n in atTop,
      ∀ i ∈ S, census (output (v n) w) i = w.1 i := by
  have h1 : ∀ᵐ w ∂ensemble P μ, ∀ l, (w.2 l:ℝ) < 1 :=
    Measure.quasiMeasurePreserving_snd.ae (fair_lt hμ)
  filter_upwards [ae_all_iff.mpr (fun n => finite_keep hm hμ (hv n)),h1] with w hw hu
  apply (eventually_all_finset S).mpr
  intro i _
  have ht : ∀ᶠ n in atTop, ∀ k ∈ range (w.1 i), (w.2 (i,k):ℝ) < v n i :=
    (eventually_all_finset _).mpr fun k _ => (hf i).eventually (lt_mem_nhds (hu (i,k)))
  filter_upwards [ht] with n hn
  apply bag_count
  intro k
  change (i,k) ∈ (cut (v n) w:Set Slot) ↔ _
  rw [cut_eq _ (hw n)]
  exact ⟨And.left,fun h => ⟨h,(hn k (mem_range.mpr h)).le⟩⟩

theorem local_limit [IsProbabilityMeasure P] (hm : BoundedMeans P) (hμ : Fair μ)
    {v : ℕ → ℤ → ℝ} (hv : ∀ n, ProbCut (v n))
    (hf : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 1)) {D : Set Counts}
    (hd : MeasurableSet D) (hr : Reads I D) :
    Tendsto (fun n => (retained P μ (v n)).real (census ⁻¹' D)) atTop (𝓝 (P.real D)) := by
  let C := fun n => output (v n) ⁻¹' (census ⁻¹' D)
  let E : Set LabSpace := Prod.fst ⁻¹' D
  have hs := hd.preimage (measurable_of_countable census)
  have hC (n) : MeasurableSet (C n) := hs.preimage (output_meas _)
  have hE : MeasurableSet E := hd.preimage measurable_fst
  have h0 : (ensemble P μ).real E = P.real D := by
    rw [show (ensemble P μ).real E = ((ensemble P μ).map Prod.fst).real D from
      (map_measureReal_apply measurable_fst hd).symm,ensemble,Measure.map_fst_prod,
      measure_univ,one_smul]
  have h : Tendsto (fun n => ∫ w, (C n).indicator (1 : LabSpace → ℝ) w ∂ensemble P μ)
      atTop (𝓝 (∫ w, E.indicator (1 : LabSpace → ℝ) w ∂ensemble P μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (measurable_one.indicator (hC n)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun w => ?_) ?_
    · by_cases h : w ∈ C n <;> simp [h]
    filter_upwards [recover hm hμ hv hf I] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with n hn
    have he : w ∈ C n ↔ w ∈ E := hr _ _ hn
    by_cases h' : w ∈ E <;> simp [he,h']
  simp only [integral_indicator_one (hC _),integral_indicator_one hE,h0] at h
  simpa only [retained,map_measureReal_apply (output_meas _) hs] using h

end Mimics.Pattern

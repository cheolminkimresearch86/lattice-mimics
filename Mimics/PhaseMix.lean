module

public import Mimics.PhaseBounds

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}

open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}
variable {ha : 0 < a} {Q : Measure Counts} {η : Measure ℝ}

theorem independent_mimic [IsProbabilityMeasure Q] (hB : 0 < B)
    (hc : ∀ᵐ N ∂Q, ∀ j, N j ≤ 2) (hm : ∀ θ : ℝ, Mimic B (fixed ha θ Q))
    (hη : Phase η) : Mimic B (physical ha (η.prod Q)) := by
  let _ := hη.1
  have hg := (grid_measurable ha).aemeasurable (μ:=η.prod Q)
  have hs := phase_sums (η:=η) hB hm
  refine ⟨(Measure.isProbabilityMeasure_map_iff hg).mpr inferInstance,fun n hn F hf => ?_⟩
  have hme := factorial_measurable_ae (Y:=id) measurable_id hs F
  simp only [id_eq] at hme
  have hi : Integrable (fun p : Joint => (grid ha p.1 p.2).factorialSum F) (η.prod Q) := by
    obtain ⟨K,hK⟩ := phase_bound ha F
    refine (integrable_const K).mono' (hme.comp_aemeasurable hg) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hη.2,
      Measure.quasiMeasurePreserving_snd.ae hc] with p hp hq
    exact hK _ hp _ hq
  refine ⟨hs.mono (fun _ h => h n F),(integrable_map_measure hme hg).mpr hi,?_⟩
  rw [physical,integral_map hg hme,integral_prod _ hi]
  have hw (θ : ℝ) := ((hm θ).2 n hn F hf).2.2
  simp only [fixed,(embedding_grid ha _).integral_map] at hw
  simp only [hw,integral_const,probReal_univ,one_smul]

end Mimics.Quad

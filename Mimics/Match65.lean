module

public import Mimics.Common
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section
/-! The link between §2.2 and the common-measure argument of §6.6. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Mimics
variable {Ω : Type*} [MeasurableSpace Ω] {P Q ν : Measure Ω}
    {T : Set (Ω → ℂ)} {τ : ℕ → Ω ≃ᵐ Ω}

theorem shift_solution (e : Ω ≃ᵐ Ω) (hi : P.map e = P)
    (ht : ∀ f ∈ T, f ∘ e ∈ T) (hq : Solution P T Q) : Solution P T (Q.map e) := by
  have : IsProbabilityMeasure Q := hq.1
  refine ⟨⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ]; simp⟩, ?_⟩
  intro f hf
  have hc := hq.2 (f ∘ e) (ht f hf)
  refine ⟨e.measurableEmbedding.integrable_map_iff.mpr hc.1, ?_⟩
  rw [integral_map_equiv e f]
  exact hc.2.trans (by rw [Function.comp_def, ← integral_map_equiv e f, hi])

/-- The density is clipped only on a null set. P dominates the common
submeasure because P itself is a solution. No condition Q ≪ P is needed. -/
theorem mix_submeasure [IsProbabilityMeasure P] (hm : MixingInput P τ)
    (hle : ν ≤ P) (s : Set Ω) (hs : MeasurableSet s) :
    Tendsto (fun n => ν.real (τ n ⁻¹' s)) atTop (𝓝 (ν.real univ * P.real s)) := by
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (hle univ) (measure_lt_top P _)⟩
  have hac : ν ≪ P := Measure.absolutelyContinuous_of_le hle
  let g := fun x => min (ν.rnDeriv P x).toReal 1
  have hmeas : Measurable g := (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const
  have hbound (x : Ω) : g x ∈ Icc (0:ℝ) 1 :=
    ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩
  have heq : g =ᵐ[P] fun x => (ν.rnDeriv P x).toReal := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hle] with x hx
    have hx1 : ν.rnDeriv P x ≤ 1 := hx
    exact min_eq_left (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx1)
  have hi (u : Set Ω) : (∫ x in u, g x ∂P) = ν.real u := by
    rw [integral_congr_ae (ae_restrict_of_ae heq), Measure.setIntegral_toReal_rnDeriv hac u]
  have ht := hm g hmeas hbound s hs
  simp_rw [hi, show (∫ x, g x ∂P) = ν.real univ by simpa using hi univ] at ht
  exact ht

theorem common_claim (P : Measure Ω) (T : Set (Ω → ℂ)) (τ : ℕ → Ω ≃ᵐ Ω) :
    CommonClaim P T τ := by
  rintro hp hi ht hm ⟨μ,hμ,hc⟩ Q hq
  have : IsProbabilityMeasure P := hp.1
  have step : Removable P (Solution P T) := fun _ hr _ h0 h1 hle => peel hp hr h0 h1 hle
  exact common_class (fun _ hr => hr.1) step hp (fun n => τ n) (fun n => (τ n).symm)
    (fun n => (τ n).measurable) (fun n => (τ n).symm.measurable)
    (fun n x => (τ n).apply_symm_apply x)
    (fun _ hr n => shift_solution _ (hi n) (ht n) hr)
    (fun _ hν s hs => mix_submeasure hm hν s hs)
    μ hμ hc hq

end Mimics

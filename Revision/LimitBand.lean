module
public import Revision.Dominated
@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped FourierTransform ContDiff
namespace Mimics.Pattern.FixedRadius
set_option maxHeartbeats 900000
variable {R γ d : ℝ} {g : ℝ → ℝ}

theorem transform_support (R : ℝ) (hγ : 0 < γ) (hg : SpanR d g)
    {ξ : ℝ} (hξ : d+γ/π < |ξ|) : 𝓕 (product R γ g) ξ = 0 := by
  have ht := (transform_uniform R hγ hg).tendsto_at ξ
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨f,hf,hw⟩ := partial_width R hγ hg hm
  rw [←hf,←SchwartzMap.fourier_coe]
  exact (hw ξ hξ).symm

/-- Smoothness of the compactly supported transform follows from all moments.
Inverting it proves the Schwartz assertion for the product in one step. -/
theorem product_schwartz (R : ℝ) (hγ : 0 < γ) (hg : SpanR d g) :
    SpanR (d+γ/π) (fun x => limit R γ x ^ 2 * g x) := by
  let f := product R γ g
  have hc : HasCompactSupport (𝓕 f) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a:= -(d+γ/π)) (b:=d+γ/π))
    intro ξ hξ
    apply abs_le.mp
    exact le_of_not_gt fun he => hξ (transform_support R hγ hg he)
  have hs : ContDiff ℝ ∞ (𝓕 f) := Real.contDiff_fourier fun k _ => product_moment R γ hg k
  let F := hc.toSchwartzMap hs
  have hi : Integrable (𝓕 f) := F.integrable
  have he : 𝓕⁻ (𝓕 f) = f :=
    (product_cont hg).fourierInv_fourier_eq (product_integrable R γ hg) hi
  refine ⟨𝓕⁻ F,?_,?_⟩
  · intro x
    rw [SchwartzMap.fourierInv_coe]
    exact congrFun he x
  · intro ξ hξ
    rw [FourierTransform.fourier_fourierInv_eq]
    exact transform_support R hγ hg hξ

open Mimics.Scalar
theorem strict_product {r : ℕ} (hr : 0 < r) (hγ : 0 < γ) (S : Finset ℤ)
    {Φ : ℝ → ℝ} (hΦ : SpanR (1/(r:ℝ)) (fun x => Φ (x/r))) :
    SpanR (1/(r:ℝ) + (low (strip r (2*r) S)).length/(2*((2*r:ℕ):ℝ)) + γ/π)
      (fun x => shape r S x * limit r γ x ^ 2 * Φ (x/r)) := by
  have hh := SpanR.shaped (a:=1) (d:=1/(r:ℝ)) (by simpa using hΦ :
    SpanR ((1/(r:ℝ))/1) (fun x => Φ (x/r))) one_pos hr S
  simp only [div_one] at hh
  convert product_schwartz r hγ hh using 1
  funext x;ring
end Mimics.Pattern.FixedRadius

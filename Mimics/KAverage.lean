module

public import Mimics.KOrders
public import Mimics.HoleBandwidth

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

open scoped FourierTransform ContDiff
open SchwartzMap
variable {r : ℕ} {X : Measure Config}

def cutoff := (⟨1,2,zero_lt_one,one_lt_two⟩ : ContDiffBump (0 : ℝ))

def taper : SchwartzMap ℝ ℂ := Work2.schwartzOfCompactSmooth (fun x => (cutoff x:ℂ))
  (Complex.ofRealCLM.contDiff.comp cutoff.contDiff)
  (cutoff.hasCompactSupport.comp_left (by simp : (↑(0:ℝ):ℂ) = 0))

def kernel : SchwartzMap ℝ ℂ := 𝓕 taper

theorem taper_at (s : ℝ) : taper s = ∫ u, Work2.modulation u s * kernel u := by
  rw [←Hole.inv_formula,kernel,FourierTransform.fourierInv_fourier_eq]

def along (r : ℕ) (c : ℝ) : Coordinates r →L[ℝ] ℝ :=
  c • ∑ i : Fin r, (ContinuousLinearMap.proj i : Coordinates r →L[ℝ] ℝ)

theorem along_eq (c : ℝ) (ξ : Coordinates r) : along r c ξ = c * total ξ := by
  simp [along,total]

def average (c : ℝ) (F : Test r) : Test r :=
  synth r (smulLeftCLM ℂ (taper ∘ along r c) (spectrum r F))

theorem average_spectrum (c : ℝ) (F : Test r) (ξ : Coordinates r) :
    Work2.Model.fourier (average c F) ξ = taper (c*total ξ) * Work2.Model.fourier F ξ := by
  rw [average,fourier_synth,smulLeftCLM_apply_apply (taper.hasTemperateGrowth.comp
    (along r c).hasTemperateGrowth),Function.comp_apply,along_eq,spectrum_eq,smul_eq_mul]

theorem residual (c : ℝ) (F : Test r) : KTest (F - average c F) := by
  intro ξ hξ
  left
  intro hz
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hξ
  have h : ∀ᶠ y in 𝓝 ξ, cutoff (c*total y) = 1 :=
    (((total_smooth r).continuous.const_mul c).tendsto ξ).eventually
      (by rw [hz,mul_zero];exact cutoff.eventuallyEq_one)
  filter_upwards [h] with η hη
  have he : taper (c*total η) = 1 := congrArg Complex.ofReal hη |>.trans Complex.ofReal_one
  rw [fourier_sub,Pi.sub_apply,average_spectrum,he,one_mul,sub_self]
  rfl

theorem average_move (c t : ℝ) (F : Test r) :
    average c (translated F (fun _ => t) - F) =
      translated (average c F) (fun _ => t) - average c F := by
  apply analyze_inj
  funext ξ
  rw [average_spectrum,fourier_sub,fourier_sub,Pi.sub_apply,Pi.sub_apply,
    translation_phase,translation_phase,average_spectrum]
  ring

theorem mean_difference (h : KLaw X) (hr : 0 < r) (F : Test r) (t c : ℝ) :
    mean X (translated F (fun _ => t)) - mean X F =
      mean X (average c (translated F (fun _ => t) - F)) := by
  let _ := h.1
  let D := translated F (fun _ => t) - F
  have hh := (h.2 r hr _ (residual c D)).2.2
  change mean X (D-average c D) = ref (D-average c D) at hh
  have hs := mean_sub (narrow_pos hr) hr (narrow h hr)
  have he (G : Test r) : ref (translated G (fun _ => t)) = ref G := reference_translate _ _
  rw [hs,ref_sub,show ref D = 0 by unfold D;rw [ref_sub,he,sub_self],
    show ref (average c D) = 0 by unfold D;rw [average_move,ref_sub,he,sub_self],
    sub_self] at hh
  rw [←hs]
  exact sub_eq_zero.mp hh

end Mimics.HalfTest

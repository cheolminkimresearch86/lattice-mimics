module

public import Mimics.KExponential
public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

open ProbabilityTheory
variable {X Y : Measure Config} {f : Config → ℝ}

theorem complex_zero (h : (0:ℝ) ∈ interior (integrableExpSet f X)) (n : ℕ) :
    iteratedDeriv n (complexMGF f X) 0 = ((∫ C, f C ^ n ∂X : ℝ) : ℂ) := by
  have h' : (0:ℂ).re ∈ interior (integrableExpSet f X) := h
  rw [iteratedDeriv_complexMGF h',←integral_complex_ofReal]
  simp only [zero_mul,Complex.exp_zero,mul_one,Complex.ofReal_pow]

theorem exponential_unique (hx : (0:ℝ) ∈ interior (integrableExpSet f X))
    (hy : (0:ℝ) ∈ interior (integrableExpSet f Y))
    (he : ∀ n : ℕ, (∫ C, f C ^ n ∂X) = ∫ C, f C ^ n ∂Y) :
    (∫ C, Complex.exp (Complex.I * (f C:ℂ)) ∂X) =
      ∫ C, Complex.exp (Complex.I * (f C:ℂ)) ∂Y := by
  have h1 : AnalyticAt ℂ (complexMGF f X) 0 := analyticAt_complexMGF hx
  have h2 : AnalyticAt ℂ (complexMGF f Y) 0 := analyticAt_complexMGF hy
  have he' (n : ℕ) : iteratedDeriv n (complexMGF f X) 0 = iteratedDeriv n (complexMGF f Y) 0 := by
    rw [complex_zero hx,complex_zero hy,he n]
  have hh := h1.hasFPowerSeriesAt
  simp_rw [he'] at hh
  have hg : complexMGF f X =ᶠ[𝓝 0] complexMGF f Y := by
    filter_upwards [hh.eventually_hasSum_sub,h2.hasFPowerSeriesAt.eventually_hasSum_sub] with z hz hy'
    exact hz.unique hy'
  let S := interior (integrableExpSet f X) ∩ interior (integrableExpSet f Y)
  have hs : Convex ℝ S := convex_integrableExpSet.interior.inter convex_integrableExpSet.interior
  have ha : AnalyticOnNhd ℂ (complexMGF f X) (Complex.reLm ⁻¹' S) :=
    fun _ hz => analyticAt_complexMGF hz.1
  have hb : AnalyticOnNhd ℂ (complexMGF f Y) (Complex.reLm ⁻¹' S) :=
    fun _ hz => analyticAt_complexMGF hz.2
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb (hs.linear_preimage Complex.reLm).isPreconnected
    (show (0:ℂ) ∈ Complex.reLm ⁻¹' S from ⟨hx,hy⟩) hg
    (show Complex.I ∈ Complex.reLm ⁻¹' S from ⟨hx,hy⟩)

theorem integrable_strip (h : KLaw X) {s t M : ℝ} (hm : 0 < M)
    (hf : Integrable f X) (hb : ∀ C, |f C| ≤ M * C.realCount (Set.Icc s t)) :
    (0:ℝ) ∈ interior (integrableExpSet f X) := by
  obtain ⟨δ,hd,hi⟩ := local_exponential h s t
  have he : 0 < δ/M := div_pos hd hm
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Ioo_mem_nhds (neg_lt_zero.mpr he) he) ?_)
  intro u hu
  change Integrable (fun C => Real.exp (u * f C)) X
  apply hi.mono' (Real.continuous_exp.comp_aestronglyMeasurable (hf.aestronglyMeasurable.const_mul u))
  filter_upwards with C
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  have hl : |u| * M ≤ δ := ((lt_div_iff₀ hm).mp (abs_lt.mpr hu)).le
  refine (le_abs_self (u * f C)).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (hb C) (abs_nonneg _)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hl ENNReal.toReal_nonneg

end Mimics.HalfTest

module

public import Mimics.TraceLocal

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

open scoped ContDiff
variable {r : ℕ} {F : Test r}

def wave (x : ℝ) := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

theorem wave_ne {x : ℝ} (hx : x ≠ 0) (hu : |x| < 1) : wave x ≠ 1 := by
  intro h
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
  have he : x = (n:ℝ) := by
    apply mul_left_cancel₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity)
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hn]
    push_cast
    ring
  rw [he] at hu hx
  have h1 : |n| < 1 := by exact_mod_cast hu
  rw [abs_lt] at h1
  exact hx (by rw [show n = 0 by omega,Int.cast_zero])

theorem wave_diff : ContDiff ℝ ∞ wave :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

theorem translation_phase (F : Test r) (t : ℝ) (ξ : Coordinates r) :
    fourier (translated F (fun _ => t)) ξ = fourier F ξ * wave (t * total ξ) := by
  rw [translated_fourier,wave,total,←mul_sum]

theorem difference (hc : HasCompactSupport (fourier F))
    (hz : ∀ ξ ∈ tsupport (fourier F), total ξ ≠ 0) :
    ∃ t : ℝ, ∃ H : Test r, F = translated H (fun _ => t) - H := by
  obtain ⟨D,hD⟩ := IsCompact.exists_bound_of_continuousOn hc (total_smooth r).continuous.continuousOn
  let t := (|D|+1)⁻¹
  have ht : 0 < t := by unfold t;positivity
  let u (ξ : Coordinates r) := wave (t * total ξ) - 1
  have hne (ξ) (hξ : ξ ∈ tsupport (fourier F)) : u ξ ≠ 0 := by
    refine sub_ne_zero.mpr (wave_ne (mul_ne_zero ht.ne' (hz ξ hξ)) ?_)
    rw [abs_mul,abs_of_pos ht,show t = (|D|+1)⁻¹ from rfl,inv_mul_lt_iff₀ (by positivity : 0 < |D|+1),mul_one]
    exact lt_of_le_of_lt (hD ξ hξ) (by linarith [le_abs_self D])
  have hd : ContDiff ℝ ∞ u := (wave_diff.comp (contDiff_const.mul (total_smooth r))).sub contDiff_const
  let v (ξ : Coordinates r) := fourier F ξ / u ξ
  have hs : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hx : ξ ∈ tsupport (fourier F)
    · have h : ContDiff ℝ ∞ (fourier F) := by rw [←spectrum_eq];exact (spectrum r F).smooth ⊤
      simp only [v,div_eq_mul_inv]
      exact h.contDiffAt.mul (hd.contDiffAt.inv (hne ξ hx))
    · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with x h
      change fourier F x / u x = 0
      rw [h,Pi.zero_apply,zero_div]
  have hv : HasCompactSupport v := by
    refine IsCompact.of_isClosed_subset hc (isClosed_tsupport _) ?_
    apply closure_minimal _ (isClosed_tsupport _)
    intro ξ hξ
    exact subset_tsupport _ (show ξ ∈ Function.support (fourier F) from fun h =>
      hξ (by change fourier F ξ / u ξ = 0;rw [h,zero_div]))
  let H := synth r (Work2.schwartzOfCompactSmooth v hs hv)
  refine ⟨t,H,analyze_inj ?_⟩
  rw [fourier_sub]
  funext ξ
  rw [Pi.sub_apply,translation_phase]
  have hh : fourier H ξ = v ξ := congrFun (fourier_synth _) ξ
  rw [hh,←mul_sub_one]
  change fourier F ξ = fourier F ξ / u ξ * u ξ
  by_cases hx : ξ ∈ tsupport (fourier F)
  · exact (div_mul_cancel₀ _ (hne ξ hx)).symm
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_div,zero_mul]

end Mimics.HalfTest

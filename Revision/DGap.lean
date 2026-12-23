module
public import Revision.DPulse
public import Mimics.AnchorSeparation
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Work2 Mimics.HalfTest
open scoped FourierTransform
namespace Mimics.Coupling.Derivative
set_option maxHeartbeats 750000

theorem fourier_mod (f : ℝ → ℝ) (u : ℝ) :
    𝓕 (fun y => (f y:ℂ)) (-u) = ∫ y : ℝ, (f y:ℂ) * modulation y u := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul,show -2*π*y*(-u) = 2*π*y*u by ring,mul_comm]
  rfl

theorem pulse_gap {u : ℝ} (hu : |u| ≤ 12) :
    (∫ y : ℝ, (pulse y:ℂ) * modulation y u) = 0 := by
  let F (x : ℝ) := (phi x:ℂ)
  have hd (x : ℝ) : HasDerivAt F (pulse x:ℂ) x := (phi_diff x).ofReal_comp
  have he : deriv F = fun x => (pulse x:ℂ) := funext fun x => (hd x).deriv
  have hi : Integrable F := (Coupling.pulse_int.div_const _).ofReal
  have hi' : Integrable (deriv F) := by rw [he];exact pulse_int.ofReal
  have hf : 𝓕 F (-u) = 0 := by
    rw [fourier_mod phi u]
    simp only [phi,Complex.ofReal_div,div_mul_eq_mul_div,integral_div,Coupling.pulse_gap hu,zero_div]
  rw [← fourier_mod,← he,Real.fourier_deriv hi (fun x => (hd x).differentiableAt) hi']
  dsimp only; rw [hf,smul_zero]

def decayScale (f : SchwartzMap ℝ ℂ) :=
  2^2 * (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f)
theorem decay_nn (f : SchwartzMap ℝ ℂ) : 0 ≤ decayScale f := by unfold decayScale;positivity

theorem decay_est (f : SchwartzMap ℝ ℂ) {θ : ℝ} (ht : θ ∈ Set.Ico (0:ℝ) 1) (j : ℤ) :
    ‖f (θ+j)‖ ≤ decayScale f * Tail.weight j := by
  let x : ℝ := θ+j
  have h := pow_mul_le_of_le_of_pow_mul_le (k:=0) (l:=2)
    (norm_nonneg x) (norm_nonneg (f x)) (f.norm_le_seminorm ℝ x)
    (by simpa using f.norm_pow_mul_le_seminorm ℝ 2 x :
      ‖x‖^(0+2) * ‖f x‖ ≤ SchwartzMap.seminorm ℝ 2 0 f)
  simp only [pow_zero,one_mul,Nat.cast_ofNat] at h
  have hw := Tail.point_weight x
  rw [show ⌊x⌋ = j by rw [show x = θ+j from rfl,Int.floor_add_intCast,
    Int.floor_eq_zero_iff.mpr ht,zero_add]] at hw
  exact h.trans (mul_le_mul_of_nonneg_left hw (decay_nn _))

def scale := (coeff * decayScale kernel + decayScale kPrime) / Coupling.pulse 0
theorem scale_nn : 0 ≤ scale :=
  div_nonneg (add_nonneg (mul_nonneg coeff_nn (decay_nn _)) (decay_nn _)) pulse_origin.le

theorem pulse_major {θ : ℝ} (ht : θ ∈ Set.Ico (0:ℝ) 1) (j : ℤ) :
    |pulse (θ+j)| ≤ scale * Tail.weight j := by
  rw [pulse,abs_div,abs_of_pos pulse_origin,scale,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ pulse_origin.le
  refine (derivative_major _).trans ?_
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (decay_est kernel ht j) coeff_nn)
    (decay_est kPrime ht j)
end Mimics.Coupling.Derivative

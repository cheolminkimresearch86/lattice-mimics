module

public import Mimics.HalfGrid

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Filter Topology
variable {d k : ℕ}
theorem v_sin (hk : 0<k) (hu : k<2*d) :
    stepV d ≤ sin (angleK d k) := by
  have hd : 0<d := by omega
  have hv := stepV_pos hd
  obtain ⟨hl,hr⟩ := angleK_range hk hu
  have h1 : stepV d ≤ sin (2*stepV d) := by
    refine le_trans ?_ (mul_le_sin (by positivity) (by linarith))
    rw [div_mul_eq_mul_div,le_div_iff₀ pi_pos]
    nlinarith [pi_le_four]
  apply h1.trans
  rcases le_total (angleK d k) (π/2) with hx|hx
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hx hl
  · rw [← sin_pi_sub (angleK d k)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

theorem tan_remainder (hd : 2≤d) :
    π/2 ≤ 2*d*tan (stepV d) ∧ 2*d*tan (stepV d) ≤ π/2+stepV d := by
  have h0 : 0<d := by omega
  let v := stepV d
  have hv : 0<v := stepV_pos h0
  have he : 2*d*v = π/2 := stepV_eq h0
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hu : v ≤ 1/2 := by nlinarith [pi_le_four]
  have h1 := one_sub_sq_div_two_le_cos (x:=v)
  have h2 : tan v ≤ v+v^3 := by
    rw [tan_eq_sin_div_cos,div_le_iff₀ (by nlinarith)]
    apply (sin_le hv.le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left h1 (show 0 ≤ v+v^3 by positivity))
    nlinarith only [mul_nonneg (show 0≤v^3 by positivity) (show 0≤1-v^2 by nlinarith)]
  change _ ≤ 2*d*tan v ∧ _
  refine ⟨he.ge.trans (mul_le_mul_of_nonneg_left (le_tan hv.le (half_range h0)) (by positivity)),?_⟩
  apply (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*(d:ℝ) by positivity)).trans
  have h3 : π/2*v ≤ 1 := by nlinarith [pi_le_four]
  linarith only [he,congrArg (fun y => y*v^2) he,mul_le_mul_of_nonneg_right h3 hv.le]

theorem symbol_range (hd : 2≤d) (hk : 0<k) (hu : k<2*d) :
    π/2 - 5/2*sin (angleK d k) ≤ symbol d k ∧ symbol d k < π/2 := by
  have hs := sinK_pos hk hu
  have he := symbol_error (by omega : 0<d) k
  rw [mid_sum hk hu,abs_of_pos hs,abs_le] at he
  obtain ⟨h1,h2⟩ := tan_remainder hd
  constructor <;> linarith [v_sin hk hu]
theorem symbol_strict (k : ℕ) (hu : k<2*d) : 4*|symbol d k| < 2*π := by
  by_cases hd : 2 ≤ d
  · by_cases hk : k=0
    · simp [symbol,hk,sinK,angleK,pi_pos]
    have hh := symbol_range hd (by omega : 0<k) hu
    rcases le_total 0 (symbol d k) with he|he
    · rw [abs_of_nonneg he];linarith [hh.2]
    rw [abs_of_nonpos he];linarith [hh.1,sin_le_one (angleK d k),pi_gt_three]
  · rw [show d=1 by omega];simp [symbol,pi_pos]
theorem symbol_limit : Tendsto (fun d : ℕ => 4*|symbol d 1|) atTop (𝓝 (2*π)) := by
  have hx : Tendsto (fun d : ℕ => angleK d 1) atTop (𝓝 0) := by
    have hl := tendsto_const_nhds (x:=π) (f:=atTop (α:=ℕ)) |>.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<4))
    simpa [angleK,stepV] using hl.const_mul 2
  have hsin : Tendsto (fun d => sin (angleK d 1)) atTop (𝓝 (sin 0)) := (continuous_sin.tendsto 0).comp hx
  have ht := (hsin.const_mul (5/2)).const_sub (π/2)
  rw [sin_zero,mul_zero,sub_zero] at ht
  have he : Tendsto (fun d => symbol d 1) atTop (𝓝 (π/2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 2] with d hd
      exact (symbol_range hd (by decide : 0<1) (by omega)).1
    · filter_upwards [eventually_ge_atTop 2] with d hd
      exact (symbol_range hd (by decide : 0<1) (by omega)).2.le
  have hh := he.abs.const_mul 4
  rwa [abs_of_pos (by positivity : (0:ℝ)<π/2),show 4*(π/2)=2*π by ring] at hh

end Mimics.Cuts

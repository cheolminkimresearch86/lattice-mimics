module

public import Mimics.ExteriorNoise
public import Mimics.DriftIntegral

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

theorem scaled_pos (h : ComponentData N n K H c C b e v)
    (side : Bool) (ht : 0 < t) (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ scaledRay (radius n K) t (inward n K side b) u :=
  mul_nonneg (weight_unit (positive_radius n K) ht hu).1
    (div_nonneg (inward_nonneg h side u) (sqrt_nonneg u))

theorem scaled_drift (h : ComponentData N n K H c C b e v) (side : Bool) (ht : 0 < t) :
    0 ≤ π*√t * correction (radius n K) (drift n K b) (tip (radius n K) side (-t)) := by
  have hr := positive_radius n K
  rw [corr_transform hr ht side]
  exact intervalIntegral.integral_nonneg (by positivity) (fun u hu => scaled_pos h side ht u hu.1)

theorem exterior_drift (h : ComponentData N n K H c C b e v) (side : Bool)
    (hN : 1 ≤ N) (hk : (K:ℝ) ≤ √(N:ℝ)) (hc : 0 < c) (ht : 0 < t) (hu : t ≤ √(N:ℝ)) :
    (Cuts.ell N 1-13)/2 * (1/8*c) ≤
      π*√t * correction (radius n K) (drift n K b) (tip (radius n K) side (-t)) := by
  have hr := positive_radius n K
  rw [corr_transform hr ht side]
  apply drift_rings h hN hk le_rfl side hc (by norm_num)
    (ray_scaled_int hr ht le_rfl (by positivity) (inward_int h side _ _))
    (fun u hu => scaled_pos h side ht u hu.1)
  intro j hj u hu'
  obtain ⟨hj1,_,h1,h2,_,h3⟩ := ring_bounds h.large.lower hk le_rfl hj
  have hl := (hu.trans h3).trans hu'.1
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj1
  have h0 := ht.trans_le hl
  have ha := weight_lower hr ht hl (hu'.2.trans h1)
  have hb : √u ≤ 2*√(j:ℝ) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt hp.le]
    exact ⟨by positivity,by linarith [hu'.2]⟩
  rw [scaledRay,weightedFn,←mul_div_assoc,div_mul_eq_mul_div, mul_comm _ (inward n K side b u)]
  have he : 1/8/√(j:ℝ) ≤ rayWeight (radius n K) t u / √u := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ha (sqrt_nonneg (j:ℝ))]
  convert mul_le_mul_of_nonneg_right he (inward_nonneg h side u) using 1 <;> ring

end Mimics.Endpoint

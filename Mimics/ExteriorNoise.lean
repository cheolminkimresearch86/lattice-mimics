module

public import Mimics.RayNear
public import Mimics.TwoMonotone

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

theorem radius_one (n : ℕ) (hk : 2 ≤ K) : 1 ≤ radius n K := by
  have hh : 2 ≤ (K:ℝ) := by exact_mod_cast hk
  unfold radius;linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem scaled_far (h : ComponentData N n K H c C b e v) (side : Bool) (ht : 0 < t) :
    |∫ u in (1:ℝ)..2*radius n K, scaledRay (radius n K) t (errorField n K side e v) u| ≤
      2 * (errorConst K C * tailScale N 1) := by
  have hr := positive_radius n K
  have hh : 1 ≤ 2*radius n K := by linarith [radius_one n h.guards]
  have hi := weight_interval (error_int h side _ _) zero_lt_one (zero_lt_one.trans_le hh)
  have hv : ContinuousOn (rightFactor (radius n K) t) (Set.uIcc 1 (2*radius n K)) := by
    unfold rightFactor;fun_prop
  have hg := hi.continuousOn_mul hv
  simp only [scaledRay,rayWeight,mul_assoc]
  rw [←one_mul (2 * (errorConst K C * tailScale N 1))]
  apply mono_weight hh ((left_mono ht).mono (fun _ hu => zero_le_one.trans hu.1))
    (factor_unit hr ht zero_le_one).1.1 (factor_unit hr ht (by positivity)).1.2 hg
  intro r hr'
  rw [←one_mul (2 * (errorConst K C * tailScale N 1))]
  apply anti_weight hr'.2 ((right_anti hr ht).antitoneOn _) (factor_unit hr ht (by positivity : 0 ≤ 2*radius n K)).2.1
    (factor_unit hr ht (zero_le_one.trans hr'.1)).2.2
    (weight_interval (error_int h side _ _) (zero_lt_one.trans_le hr'.1)
      (zero_lt_one.trans_le hh))
  exact fun _ hu => two_tails h side le_rfl hr'.1 hu.1 hu.2

theorem exterior_noise (h : ComponentData N n K H c C b e v) (side : Bool) (ht : 0 < t) :
    |π*√t*correction (radius n K) (noise n K e v) (tip (radius n K) side (-t))| ≤
      4 * errorConst K C * tailScale N 1 := by
  have hc := h.pos
  have hr := positive_radius n K
  have hu := error_int h side 0 1
  have h1 := ray_scaled_int hr ht le_rfl zero_le_one hu
  have h2 := ray_scaled_int hr ht zero_le_one (by positivity : 0 ≤ 2*radius n K)
    (error_int h side _ _)
  rw [corr_transform hr ht side]
  change |∫ u in (0:ℝ)..2*radius n K, scaledRay (radius n K) t (errorField n K side e v) u| ≤ _
  rw [←intervalIntegral.integral_add_adjacent_intervals h1 h2]
  apply (abs_add_le _ _).trans
  apply (add_le_add (ray_near hr ht (by positivity) hu (error_cap h side)) (scaled_far h side ht)).trans
  have hh := le_mul_of_one_le_right (error_const_pos K hc).le (scale_one N 1)
  linarith [error_const_cap K hc]

end Mimics.Endpoint

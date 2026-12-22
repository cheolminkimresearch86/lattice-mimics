module

public import Mimics.WeightedGain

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

theorem far_noise (h : ComponentData N n K H c C b e v) (side : Bool)
    (hd : 1 ≤ d) (hdr : d ≤ radius n K) :
    |∫ u in 2*d..2*radius n K, gainFn (radius n K) d (errorField n K side e v) u| ≤
      8*errorConst K C*√d*tailScale N d := by
  have hp := zero_lt_one.trans_le hd
  have hr := positive_radius n K
  have hu : 2*d ≤ 2*radius n K := by linarith
  have hi := weight_interval (error_int h side _ _) (show 0 < 2*d by positivity)
    (show 0 < 2*radius n K by positivity)
  have hh := anti_weight hu (far_anti hp hdr)
    (mul_nonneg (sqrt_nonneg _) (gain_nonneg hr.le _ _) : 0 ≤ farWeight (radius n K) d (2*radius n K))
    (far_cap hp hdr) hi (fun _ hx => two_tails h side hd (by linarith : d ≤ 2*d) hx.1 hx.2)
  have he : (∫ u in 2*d..2*radius n K, gainFn (radius n K) d (errorField n K side e v) u) =
      ∫ u in 2*d..2*radius n K, farWeight (radius n K) d u * weightedFn (errorField n K side e v) u := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hu]
    intro u hlu
    have h0 : 0 < u := by linarith [hlu.1]
    dsimp only [gainFn,farWeight,weightedFn];field_simp
  rw [he]
  exact hh.trans_eq (by ring)

end Mimics.Endpoint

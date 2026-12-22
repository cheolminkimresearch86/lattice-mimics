module

public import Mimics.ShellKernel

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

def nearCoeff (N K : ℕ) (C d : ℝ) := 96*errorConst K C*√d*tailScale N d

theorem gain_reverse (R d : ℝ) (f : ℝ → ℝ) :
    gainFn R d f = fun u => inwardGain R d u * f u := funext fun _ => mul_comm _ _

theorem pair_shell (h : ComponentData N n K H c C b e v)
    (side : Bool) (hd : 1 ≤ d) (hd' : d ≤ 8*N) (hdr : d ≤ radius n K) (j : ℕ) :
    let F := gainFn (radius n K) d (errorField n K side e v)
    let cap := nearCoeff N K C d * (((j:ℝ)+1)^2/2^j)
    |∫ u in d-width d j..d-width d (j+1), F u| ≤ cap ∧
    |∫ u in d+width d j..d+width d (j+1), F u| ≤ cap := by
  have hd0 := zero_lt_one.trans_le hd
  have h0 := width_pos hd0 j
  have h1 := width_pos hd0 (j+1)
  have h2 := width_lt hd0 j
  have h3 := width_le hd0 j
  have h4 := shell_profile hd0 hdr j
  have hh : 6*((j:ℝ)+1)*shellCap N K C d j =
      nearCoeff N K C d * (((j:ℝ)+1)^2/2^j) := by unfold nearCoeff shellCap;ring
  have hu : ∀ u, 0 ≤ inwardGain (radius n K) d u := fun _ =>
    gain_nonneg (positive_radius n K).le _ _
  dsimp only
  rw [gain_reverse,←hh]
  constructor
  · apply mono_weight (by linarith) (tip_mono_left hd0 hdr (by linarith) (by linarith))
      (hu _) h4.1 (error_int h side _ _)
    intro r hr
    exact shell_error h side hd hd' hdr (by linarith [hr.1]) hr.2 (by linarith) (by linarith [hr.1])
  · rw [intervalIntegral.integral_symm,abs_neg]
    apply anti_weight (by linarith) (tip_mono_right hd0 hdr (by linarith) (by linarith))
      (hu _) h4.2 (error_int h side _ _)
    intro r hr
    exact shell_error h side hd hd' hdr (by linarith) hr.1 (by linarith [hr.2]) (by linarith [hr.2])

end Mimics.Endpoint

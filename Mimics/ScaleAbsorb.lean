module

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

theorem scale_small (A : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, A * t ^ (3/4:ℝ) < δ*t := by
  have hu := tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  filter_upwards [eventually_gt_atTop (0:ℝ),hu.eventually (eventually_gt_atTop (A/δ))] with t ht hh
  change A/δ < √(√t) at hh
  rw [div_lt_iff₀ hδ] at hh
  rw [Cuts.three_fourths ht]
  apply (mul_lt_mul_of_pos_right hh (by positivity : 0 < √t * √(√t))).trans_eq
  rw [show √(√t)*δ*(√t*√(√t))=δ*√t*√(√t)^2 by ring,
    sq_sqrt (sqrt_nonneg t),mul_assoc,←sq,sq_sqrt ht.le]

theorem absorb_scale (ha : 0 ≤ A) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, 1 ≤ t → A*t^(3/4:ℝ) ≤ δ*t + T := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (scale_small A hδ)
  refine ⟨A*(max b 1)^(3/4:ℝ),by positivity,fun t ht => ?_⟩
  have hp := zero_lt_one.trans_le ht
  by_cases h : b ≤ t
  · exact (hb t h).le.trans (le_add_of_nonneg_right (by positivity))
  exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hp.le ((not_le.mp h).le.trans (le_max_left _ _)) (by norm_num)) ha)

theorem ell_top : Tendsto (fun N : ℕ => Cuts.ell N 1) atTop atTop := by
  refine tendsto_atTop_mono (f:=fun N : ℕ => log N) ?_
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  intro N
  unfold Cuts.ell;rw [div_one];linarith [le_max_right (0:ℝ) (log N)]

theorem quarter_growth (hn : 1 ≤ N) : Cuts.ell N 1 ≤ 4*√(√(N:ℝ)) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le h1
  have hh := log_le_sub_one_of_pos (show 0 < √(√(N:ℝ)) by positivity)
  rw [log_sqrt (sqrt_nonneg _),log_sqrt hp.le] at hh
  rw [Cuts.ell,div_one,max_eq_right (log_nonneg h1)]
  linarith

theorem small_tail (A : ℝ) (hc : 0 < c) (hρ : ρ < 1) :
    ∀ᶠ N : ℕ in atTop,
      A*tailScale N 1 < (Cuts.ell N 1-13)/2 * (1/8*c) ∧
      A*tailScale N 1 < π * √(√(N:ℝ)) * density N ρ := by
  have hu := ell_top.eventually (scale_small A (by positivity : 0 < c/32))
  have hv := ell_top.eventually (scale_small A (show 0 < π*((1-ρ)/2)/4 from
    div_pos (mul_pos pi_pos (by linarith)) (by norm_num)))
  filter_upwards [hu,hv,density_eventually hρ,ell_top.eventually (eventually_ge_atTop (26:ℝ)),
    eventually_ge_atTop (1:ℕ)] with N h1 h2 h3 h4 hn
  constructor
  · apply h1.trans_le
    nlinarith
  · apply h2.trans_le
    have ht : 0 < (1-ρ)/2 := by linarith
    have hm := mul_le_mul_of_nonneg_left (quarter_growth hn)
      (show 0 ≤ π*((1-ρ)/2)/4 by positivity)
    linarith only [hm,mul_le_mul_of_nonneg_left h3 (show 0 ≤ π*√(√(N:ℝ)) by positivity)]

end Mimics.Endpoint

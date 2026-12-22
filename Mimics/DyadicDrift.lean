module

public import Mimics.DyadicRings
public import Mimics.ExteriorDrift
public import Mimics.GainIntegral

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

theorem ring_drift_dyadic (h : DyadicData N n K H c C b e v)
    (hk : (K:ℝ) ≤ √(N:ℝ)) (hd : 1 ≤ d)
    (hj : InRing N d j) (hdj : DyadicRadius j) (side : Bool) :
    c*√(j:ℝ) ≤ ∫ u in gridline K j..gridline K (2*j), inward n K side b u := by
  have hc := h.core.pos
  have he := h.rings side j hdj (by linarith [hj.2.1,sqrt_nonneg (N:ℝ)]) (by have := hj.2.2;omega)
  rw [two_mul, inward_mass (by positivity) (drift_cap h.core)
    (ring_bounds h.core.large.lower hk hd hj).2.1 K side]
  exact he

theorem drift_rings_dyadic (h : DyadicData N n K H c C b e v)
    (hN : 1 ≤ N) (hk : (K:ℝ) ≤ √(N:ℝ)) (hd : 1 ≤ d) (side : Bool)
    (hc : 0 < c) (ha : 0 ≤ A)
    (hf : IntervalIntegrable f volume 0 (2*radius n K))
    (hu : ∀ u ∈ Set.Icc 0 (2*radius n K), 0 ≤ f u)
    (hl : ∀ j, InRing N d j → ∀ u ∈ Set.Icc (gridline K j) (gridline K (2*j)),
      A/√(j:ℝ)*inward n K side b u ≤ f u) :
    (Cuts.ell N d-13)/2 * (A*c) ≤ ∫ u in (0:ℝ)..2*radius n K, f u := by
  apply dyadic_integral h.core.large.lower hN hk hd (by positivity) hf hu
  intro j hj hdj
  have hh := ring_bounds h.core.large.lower hk hd hj
  have hp : 0 < (j:ℝ) := by exact_mod_cast hh.1
  have hg := grid_le (by omega : j ≤ 2*j) K
  have hr := positive_radius n K
  have hi := ordered_interval hf (by unfold gridline;positivity) hg (hh.2.2.1.trans (by linarith))
  apply le_trans _ (intervalIntegral.integral_mono_on hg
    ((inward_int h.core side _ _).const_mul (A/√(j:ℝ))) hi (hl j hj))
  rw [intervalIntegral.integral_const_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (ring_drift_dyadic h hk hd hj hdj side) (by positivity))
  exact le_of_eq (by field_simp)

theorem interior_rings_dyadic (h : DyadicData N n K H c C b e v)
    (hN : 1 ≤ N) (hk : (K:ℝ) ≤ √(N:ℝ)) (hc : 0 < c)
    (hx : |x| < radius n K) (hd : 1 ≤ radius n K - |x|) :
    (Cuts.ell N (radius n K - |x|)-13)/2 * (√(radius n K - |x|)/4*c) ≤
      ∫ y, drift n K b y * gain (radius n K) x y ∂innerVol (radius n K) := by
  obtain ⟨side,he⟩ := interior_tip hx
  obtain ⟨hi,hp⟩ := gain_push hx he (components_bdd h.core).1
  rw [hp]
  apply drift_rings_dyadic h hN hk hd side hc (by positivity) hi
  · intro u _
    exact mul_nonneg (inward_nonneg h.core side u) (gain_nonneg (positive_radius n K).le _ _)
  intro j hj u hu
  obtain ⟨_,_,h1,h2,h3,_⟩ := ring_bounds h.core.large.lower hk hd hj
  rw [gainFn,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (ring_kernel (zero_lt_one.trans_le hd) (sub_le_self _ (abs_nonneg x))
      (h3.trans hu.1) (hu.2.trans h1) (hu.2.trans h2)) (inward_nonneg h.core side _)

theorem exterior_drift_dyadic (h : DyadicData N n K H c C b e v) (side : Bool)
    (hN : 1 ≤ N) (hk : (K:ℝ) ≤ √(N:ℝ)) (hc : 0 < c) (ht : 0 < t) (hu : t ≤ √(N:ℝ)) :
    (Cuts.ell N 1-13)/2 * (1/8*c) ≤
      π*√t * correction (radius n K) (drift n K b) (tip (radius n K) side (-t)) := by
  have hr := positive_radius n K
  rw [corr_transform hr ht side]
  apply drift_rings_dyadic h hN hk le_rfl side hc (by norm_num)
    (ray_scaled_int hr ht le_rfl (by positivity) (inward_int h.core side _ _))
    (fun u hu => scaled_pos h.core side ht u hu.1)
  intro j hj u hu'
  obtain ⟨hj1,_,h1,h2,_,h3⟩ := ring_bounds h.core.large.lower hk le_rfl hj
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
  convert mul_le_mul_of_nonneg_right he (inward_nonneg h.core side u) using 1 <;> ring

end Mimics.Endpoint

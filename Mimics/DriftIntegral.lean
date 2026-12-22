module

public import Mimics.RingIntegral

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

theorem drift_cap (h : ComponentData N n K H c C b e v) :
    ∀ j < Cuts.len n, |b j| ≤ 2*C := by
  intro j hj
  rw [abs_of_nonneg (h.prof j hj).1,mul_comm]
  exact (h.prof j hj).2.trans
    (mul_le_mul_of_nonneg_left (Cuts.profile_bounds h.large j).2 h.pos.le)

theorem inward_nonneg (h : ComponentData N n K H c C b e v) (side : Bool) (u : ℝ) :
    0 ≤ inward n K side b u := by
  unfold inward toward drift cells stepFn extend
  split
  · exact (h.prof _ (by omega)).1
  · exact le_rfl

theorem inward_int (h : ComponentData N n K H c C b e v) (side : Bool) (p q : ℝ) :
    IntervalIntegrable (inward n K side b) volume p q :=
  interval_inward (mul_nonneg (by norm_num) h.pos.le) (drift_cap h) K side p q

theorem ring_drift (h : ComponentData N n K H c C b e v)
    (hk : (K:ℝ) ≤ √(N:ℝ)) (hd : 1 ≤ d)
    (hj : InRing N d j) (side : Bool) :
    c*√(j:ℝ) ≤ ∫ u in gridline K j..gridline K (2*j), inward n K side b u := by
  have hc := h.pos
  have he := h.rings side j (by linarith [hj.2.1,sqrt_nonneg (N:ℝ)]) (by have := hj.2.2;omega)
  rw [two_mul, inward_mass (by positivity) (drift_cap h)
    (ring_bounds h.large.lower hk hd hj).2.1 K side]
  exact he

theorem drift_rings (h : ComponentData N n K H c C b e v)
    (hN : 1 ≤ N) (hk : (K:ℝ) ≤ √(N:ℝ)) (hd : 1 ≤ d) (side : Bool)
    (hc : 0 < c) (ha : 0 ≤ A)
    (hf : IntervalIntegrable f volume 0 (2*radius n K))
    (hu : ∀ u ∈ Set.Icc 0 (2*radius n K), 0 ≤ f u)
    (hl : ∀ j, InRing N d j → ∀ u ∈ Set.Icc (gridline K j) (gridline K (2*j)),
      A/√(j:ℝ)*inward n K side b u ≤ f u) :
    (Cuts.ell N d-13)/2 * (A*c) ≤ ∫ u in (0:ℝ)..2*radius n K, f u := by
  apply rings_integral h.large.lower hN hk hd (by positivity) hf hu
  intro j hj
  have hh := ring_bounds h.large.lower hk hd hj
  have hp : 0 < (j:ℝ) := by exact_mod_cast hh.1
  have hg := grid_le (by omega : j ≤ 2*j) K
  have hr := positive_radius n K
  have hi := ordered_interval hf (by unfold gridline;positivity) hg (hh.2.2.1.trans (by linarith))
  apply le_trans _ (intervalIntegral.integral_mono_on hg
    ((inward_int h side _ _).const_mul (A/√(j:ℝ))) hi (hl j hj))
  rw [intervalIntegral.integral_const_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (ring_drift h hk hd hj side) (by positivity))
  exact le_of_eq (by field_simp)

end Mimics.Endpoint

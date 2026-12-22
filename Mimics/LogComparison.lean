module

public import Mimics.PeriodIntegral
public import Mimics.CountRounded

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

variable {g : ℝ → ℝ} {a' b' m' : ℝ} {Z Y : List ℝ}

open Scalar Pattern
variable {M L r : ℕ} {i : ℤ}

open Mimics.Quad Mimics.Cycle

theorem compare_eval (hN : (16:ℝ) ≤ N) (he : M=N^7) (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hz : Budgeted (-(M/2:ℝ)) (M/2) (sigma N n K ρ S) Z 4) (hx : |(i:ℝ)| ≤ M/2) :
    |evalRoots Z (fun z => clipLog N M (i-z)) - density N ρ * meanLog N M -
      potential (radius n K) (field N n K ρ S) i| ≤ 12384*log N := by
  have hp : 0 < N := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  have hm' : 0 < M := by rw [he];positivity
  have hi : Integrable (adjustment N n K ρ S) := (field_bounds hn hk hm S).1
  have hf : Continuous (fun z => clipLog N M (i-z)) :=
    (clip_cont hp M).comp (continuous_const.sub continuous_id)
  have hh := clip_cost (by linarith : (8:ℝ) ≤ N) he hz hx
  simp only [sigma,add_mul] at hh
  rw [intervalIntegral.integral_add ((hf.intervalIntegrable _ _).const_mul _)
    ((hi.intervalIntegrable).mul_continuousOn hf.continuousOn),
    intervalIntegral.integral_const_mul,clip_mean hm'] at hh
  have h := period_integral hN he hn hk hm hx S
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hh,abs_le.mp h]

theorem cap_potential (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (i : ℤ) (S : Finset ℤ) :
    potential (radius n K) (field N n K ρ S) i ≤ 24*N := by
  let R := radius n K
  have hr : 0 < R := positive_radius _ _
  have hb := field_bdd hm n K S
  rcases (not_tip i n K).lt_or_gt with hx|hx
  · obtain ⟨hf,he⟩ := interior_gain hb hx
    obtain ⟨hg,hg'⟩ := constant_surplus hx
    have hp : -R ≤ R := by linarith
    rw [intervalIntegral.integral_of_le hp,integral_Ioc_eq_integral_Ioo] at hg'
    have hi : Integrable (gain R i) (innerVol R) := hg.1.mono_set Set.Ioo_subset_Ioc_self
    rw [he]
    apply (integral_mono hf (hi.const_mul 2) ?_).trans
    · rw [integral_const_mul,show (∫ y, gain R i y ∂innerVol R) = _ from hg']
      have hs : √(R^2-(i:ℝ)^2) ≤ R := Real.sqrt_le_iff.mpr
        ⟨hr.le,sub_le_self _ (sq_nonneg _)⟩
      change 2*(π*√(R^2-(i:ℝ)^2)) ≤ 24*N
      have hu : R ≤ 3*N := radius_le hn hk
      nlinarith [mul_le_mul_of_nonneg_left hs pi_pos.le,pi_lt_four]
    intro y
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (surplus_bound hm _ _ _ _))
      (gain_nonneg hr.le _ _)
  rw [outside_zero hb hx];positivity

end Mimics.Endpoint

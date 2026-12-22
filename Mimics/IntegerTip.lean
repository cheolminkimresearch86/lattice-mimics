module

public import Mimics.SpikeArea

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

theorem tip_gap (i : ℤ) (n K : ℕ) :
    |(i:ℝ)| ≤ radius n K-1/2 ∨ radius n K+1/2 ≤ |(i:ℝ)| := by
  simpa only [radius,add_sub_cancel_right] using exterior_cases i n K

theorem not_tip (i : ℤ) (n K : ℕ) : |(i:ℝ)| ≠ radius n K := by
  rcases tip_gap i n K with h|h <;> linarith

theorem integer_tip (hN : (16:ℝ) ≤ N) (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hz : |(i:ℝ)-z| ≤ 1/4) : |adjustment N n K ρ S z| ≤ 16*(N:ℝ) := by
  have hs : |z| < radius n K ∨ radius n K + 1/4 ≤ |z| := by
    rcases tip_gap i n K with h|h
    · left;rw [abs_sub_comm] at hz;linarith [abs_sub_abs_le_abs_sub z (i:ℝ)]
    right;linarith [abs_sub_abs_le_abs_sub (i:ℝ) z]
  rw [adjustment]
  rcases hs with hs|hs
  · rw [zeta_in hs,abs_neg]
    exact (surplus_bound hm n K S _).trans (by linarith)
  apply ((field_bounds hn hk hm S).2.2.2.1 z (by linarith)).1.trans
  have h : 0 < |z|-radius n K := by linarith
  have h1 : (N:ℝ)/(|z|-radius n K) ≤ 4*N := by
    rw [div_le_iff₀ h]
    nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  nlinarith

theorem clipped_spike (hN : (16:ℝ) ≤ N) (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (hy : (i:ℝ)-z ≠ 0) :
    |adjustment N n K ρ S z| * spike (1/(2*N)) (i-z) ≤
      16*(N:ℝ) * spike (1/(2*N)) (i-z) := by
  have hp : (0:ℝ) < N := by linarith
  rcases le_total (1/(2*(N:ℝ))) |(i:ℝ)-z| with h|h
  · rw [spike_zero (by positivity) h,mul_zero,mul_zero]
  have hd : 1/(2*(N:ℝ)) ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact mul_le_mul_of_nonneg_right (integer_tip hN hn hk hm (h.trans hd)) (spike_nn (by positivity) hy)

end Mimics.Endpoint

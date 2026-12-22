module

public import Mimics.PeriodMass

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

theorem mass_cap (hN : (16:ℝ) ≤ N) (he : M=N^7) (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hz : Budgeted (-(M/2:ℝ)) (M/2) (sigma N n K ρ S) Z 4) :
    |(Z.length:ℝ) - density N ρ * M| ≤ 5 := by
  have hp : (0:ℝ) < N := by linarith
  have hm' : (0:ℝ) < M := by rw [he,Nat.cast_pow];positivity
  obtain ⟨ha,hb⟩ := wide_period hN he
  have h1 := period_mass hm' (ha.trans hb.le) hn hk hm S
  have h2 : 1152*(N:ℝ)^2/M ≤ 1 := by
    rw [he,Nat.cast_pow,div_le_iff₀ (by positivity),one_mul,show (N:ℝ)^7 = (N:ℝ)^5*(N:ℝ)^2 by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans (by norm_num : (1152:ℝ) ≤ 16^5) (by gcongr)
  have hi : Integrable (adjustment N n K ρ S) := (field_bounds hn hk hm S).1
  have h := hz.1
  unfold sigma at h
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.intervalIntegrable),
    intervalIntegral.integral_const,smul_eq_mul,show (M:ℝ)/2- -(M/2) = M by ring,
    mul_comm (M:ℝ)] at h
  rw [abs_le];constructor <;> linarith [abs_le.mp h,abs_le.mp (h1.trans h2)]

theorem round_width (hN : (16:ℝ) ≤ N) (he : M=N^7)
    (hc : |(Z.length:ℝ) - density N ρ * M| ≤ 5) :
    1/(100*(M:ℝ)) + (N:ℝ)^2/M + Z.length/(2*(M:ℝ)) < (1-ρ)/2 := by
  have hp : (0:ℝ) < N := by linarith
  have hm' : (0:ℝ) < M := by rw [he,Nat.cast_pow];positivity
  have ha : 5+2*(N:ℝ)^2+1 < M/(N:ℝ) := by
    rw [he,Nat.cast_pow,show (N:ℝ)^7/N = (N:ℝ)^6 by field_simp]
    have hb : (N:ℝ)^3 ≤ (N:ℝ)^6 := by gcongr <;> linarith
    nlinarith [mul_le_mul_of_nonneg_right hN (sq_nonneg (N:ℝ))]
  have hh := (abs_le.mp hc).2
  unfold density at hh
  apply lt_of_mul_lt_mul_right _ hm'.le
  rw [add_mul,add_mul,div_mul_cancel₀ _ hm'.ne',
    show 1/(100*(M:ℝ))*M=1/100 by field_simp,show Z.length/(2*(M:ℝ))*M=Z.length/2 by field_simp]
  rw [show (1-ρ-1/(N:ℝ))*M=(1-ρ)*M-M/(N:ℝ) by ring] at hh
  linarith

end Mimics.Endpoint

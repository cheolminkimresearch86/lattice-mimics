module

public import Mimics.NearShell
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

theorem shell_argument (hd : 0 < d) (hdr : d ≤ R)
    (hu : 0 ≤ u) (hu' : u ≤ 2*d) (hg : width d (j+1) ≤ |d-u|) :
    √d * √(2*R-d) * (√u*√(2*R-u))/(R*|d-u|) ≤ 16*4^j := by
  have hr := hd.trans_le hdr
  have hv := (width_pos hd (j+1)).trans_le hg
  have h1 : √d*√u ≤ 2*d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hd.le,sq_sqrt hu]
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have h2 := mul_le_mul h1 (rad_pair hr hd.le hu) (by positivity) (by positivity)
  calc
    _ = (√d*√u)*(√(2*R-d)*√(2*R-u)) := by ring
    _ ≤ 2*d*(2*R) := h2
    _ = 16*4^j*(R*width d (j+1)) := by rw [width,pow_succ];field_simp;norm_num
    _ ≤ _ := by gcongr

theorem shell_gain (hd : 0 < d) (hdr : d ≤ R)
    (hu : 0 ≤ u) (hu' : u ≤ 2*d) (hg : width d (j+1) ≤ |d-u|) :
    inwardGain R d u ≤ 6*((j:ℝ)+1) := by
  rw [tip_formula hd.le hdr]
  apply (arsinh_le_arsinh.mpr (shell_argument hd hdr hu hu' hg)).trans
  have h1 : 1 ≤ (4:ℝ)^j := one_le_pow₀ (by norm_num)
  have hh : √(1+(16*4^j:ℝ)^2) ≤ 1+16*4^j := by
    rw [sqrt_le_iff];constructor <;> nlinarith
  have h2 : exp (arsinh (16*4^j)) ≤ (2:ℝ)^6*4^j := by
    rw [exp_arsinh];linarith
  have hx := Real.log_le_log (exp_pos _) h2
  rw [log_exp,log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat] at hx
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have hj := Nat.cast_nonneg (α:=ℝ) j
  linarith [Cuts.log_two,mul_le_mul_of_nonneg_left ht hj]

theorem shell_profile (hd : 0 < d) (hdr : d ≤ R) (j : ℕ) :
    inwardGain R d (d-width d (j+1)) ≤ 6*((j:ℝ)+1) ∧
    inwardGain R d (d+width d (j+1)) ≤ 6*((j:ℝ)+1) := by
  have hh := width_pos hd (j+1)
  have hl := width_le hd (j+1)
  constructor
  · apply shell_gain hd hdr (by linarith) (by linarith)
    rw [sub_sub_cancel,abs_of_pos hh]
  · apply shell_gain hd hdr (by linarith) (by linarith)
    rw [show d-(d+width d (j+1))= -width d (j+1) by ring,abs_neg,abs_of_pos hh]

end Mimics.Endpoint

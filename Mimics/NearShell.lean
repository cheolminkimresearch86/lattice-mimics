module

public import Mimics.NearLength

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

def width (d : ℝ) (j : ℕ) := d/4^j
def shellCap (N K : ℕ) (C d : ℝ) (j : ℕ) :=
  16*errorConst K C*√d*tailScale N d * ((j:ℝ)+1)/2^j

theorem width_pos (hd : 0 < d) (j : ℕ) : 0 < width d j := by unfold width;positivity
theorem width_le (hd : 0 < d) (j : ℕ) : width d j ≤ d :=
  div_le_self hd.le (one_le_pow₀ (by norm_num))
theorem width_next (d : ℝ) (j : ℕ) : width d (j+1) = width d j / 4 := by
  rw [width,width,pow_succ];ring
theorem width_lt (hd : 0 < d) (j : ℕ) : width d (j+1) < width d j := by
  rw [width_next];linarith [width_pos hd j]
theorem width_sqrt (hd : 0 < d) (j : ℕ) : √(width d j) = √d/2^j := by
  rw [width,sqrt_div hd.le,show (4:ℝ)^j = ((2:ℝ)^j)^2 by
    rw [←pow_mul,mul_comm, pow_mul];norm_num,sqrt_sq (by positivity)]

theorem sqrt_scale (N : ℕ) (t : ℝ) : √(Cuts.ell N t) ≤ tailScale N t := by
  rw [tailScale,Cuts.three_fourths (Cuts.ell_pos N t)]
  exact le_mul_of_one_le_right (sqrt_nonneg _) (one_le_sqrt.mpr (one_le_sqrt.mpr (Cuts.ell_one N t)))

theorem shell_factor (N j : ℕ) (hd : 0 < d) :
    √(distFactor N d (width d j)) ≤ 4*((j:ℝ)+1)*tailScale N d := by
  have h1 := Cuts.ell_one N d
  have hj := Nat.cast_nonneg (α:=ℝ) j
  have hg := log_le_sub_one_of_pos (by linarith : 0 < 2+Cuts.ell N d)
  have he : log (2*d / width d j) ≤ 1+3*(j:ℝ) := by
    rw [width,show 2*d/(d/4^j)=2*4^j by field_simp,log_mul (by norm_num) (by positivity),log_pow]
    have hh := log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
    linarith [mul_le_mul_of_nonneg_left hh hj,Cuts.log_two]
  have hm := max_le (show (0:ℝ) ≤ 1+3*j by positivity) he
  apply le_trans _ (mul_le_mul_of_nonneg_left (sqrt_scale N d) (by positivity : 0 ≤ 4*((j:ℝ)+1)))
  rw [sqrt_le_iff,mul_pow,sq_sqrt (Cuts.ell_pos N d).le]
  unfold distFactor
  have hh : 1+(j:ℝ) ≤ (4*((j:ℝ)+1))^2/8 := by nlinarith
  exact ⟨by positivity,by
    nlinarith only [hm,hg,h1,hj,mul_le_mul_of_nonneg_right hh (Cuts.ell_pos N d).le,
      mul_le_mul_of_nonneg_left h1 hj]⟩

theorem shell_error (h : ComponentData N n K H c C b e v)
    (side : Bool) (hd : 1 ≤ d) (hd' : d ≤ 8*N) (hdr : d ≤ radius n K)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hu : q ≤ 2*d) (hs : q-p ≤ width d j) :
    |∫ u in p..q, errorField n K side e v u| ≤ shellCap N K C d j := by
  have hd0 := zero_lt_one.trans_le hd
  have hc := error_const_pos K h.pos
  apply (interval_smaller h side hd hd' hp hpq (by linarith) hu hs
    (by linarith [width_le hd0 j])).trans
  rw [width_sqrt hd0]
  apply (mul_le_mul_of_nonneg_left (shell_factor N j hd0) (by positivity)).trans_eq
  unfold shellCap;ring

end Mimics.Endpoint

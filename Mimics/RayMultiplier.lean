module

public import Mimics.IntervalFluct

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

def leftFactor (t u : ℝ) := u/(u+t)
def rightFactor (R t u : ℝ) := √((2*R-u)/(2*R+t))
def rayWeight (R t u : ℝ) := leftFactor t u * rightFactor R t u
def scaledRay (R t : ℝ) (f : ℝ → ℝ) (u : ℝ) := rayWeight R t u * weightedFn f u

theorem left_mono (ht : 0 < t) : MonotoneOn (leftFactor t) (Set.Ici 0) := by
  intro u hu v hv huv
  have h1 : 0 ≤ u := hu
  have h2 : 0 ≤ v := hv
  rw [leftFactor,leftFactor,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem right_anti (hr : 0 < R) (ht : 0 < t) : Antitone (rightFactor R t) :=
  fun _ _ huv => sqrt_le_sqrt (div_le_div_of_nonneg_right (sub_le_sub_left huv _) (by positivity))

theorem factor_unit (hr : 0 < R) (ht : 0 < t) (hu : 0 ≤ u) :
    leftFactor t u ∈ Set.Icc (0:ℝ) 1 ∧ rightFactor R t u ∈ Set.Icc (0:ℝ) 1 := by
  unfold leftFactor rightFactor
  exact ⟨⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩,
    ⟨sqrt_nonneg _,sqrt_le_iff.mpr ⟨by norm_num,by rw [one_pow,div_le_one (by positivity)];linarith⟩⟩⟩

theorem weight_unit (hr : 0 < R) (ht : 0 < t) (hu : 0 ≤ u) :
    rayWeight R t u ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := factor_unit hr ht hu
  exact ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

theorem weight_lower (hr : 0 < R) (ht : 0 < t) (hu : t ≤ u) (hv : u ≤ R) :
    1/4 ≤ rayWeight R t u := by
  have h0 := ht.trans_le hu
  have h1 : 1/2 ≤ leftFactor t u := by rw [leftFactor,le_div_iff₀ (by positivity)];linarith
  have h2 : 1/2 ≤ rightFactor R t u :=
    le_sqrt_of_sq_le (by rw [le_div_iff₀ (by positivity)];linarith)
  exact (show (1:ℝ)/4=(1/2)*(1/2) by norm_num).le.trans
    (mul_le_mul h1 h2 (by norm_num) (by linarith))

theorem tip_square (R u : ℝ) (side : Bool) :
    R^2-(tip R side u)^2 = u*(2*R-u) := by
  unfold tip;split <;> ring

theorem tip_distance (R u t : ℝ) (side : Bool) :
    |tip R side t-tip R side u| = |t-u| := by
  unfold tip;split
  · rw [show R-t-(R-u)=u-t by ring,abs_sub_comm]
  · rw [show t-R-(u-R)=t-u by ring]

theorem multiplier_eq (hr : 0 < R) (ht : 0 < t) (side : Bool)
    (hu : u ∈ Set.Ioo 0 (2*R)) :
    π*√t * omegaD R (tip R side u) (tip R side (-t)) = rayWeight R t u / √u := by
  have hp := pi_pos
  have h0 := hu.1
  have h1 := sub_pos.mpr hu.2
  have he : (tip R side (-t))^2-R^2 = t*(2*R+t) := by
    rw [←neg_sub,tip_square];ring
  rw [omegaD,tip_square,he,tip_distance,show -t-u= -(u+t) by ring,abs_neg,abs_of_pos (by positivity),
    rayWeight,leftFactor,rightFactor,sqrt_mul h0.le,sqrt_mul ht.le,sqrt_div h1.le]
  field_simp
  rw [sq_sqrt h0.le]

theorem corr_transform (hr : 0 < R) (ht : 0 < t) (side : Bool) (f : ℝ → ℝ) :
    π*√t * correction R f (tip R side (-t)) =
    ∫ u in (0:ℝ)..2*R, scaledRay R t (toward R side f) u := by
  rw [correction,←toward_all hr side,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  rw [Set.uIoc_of_le (by positivity : (0:ℝ) ≤ 2*R)]
  filter_upwards [volume.ae_ne (2*R)] with u hn hu
  have he := multiplier_eq hr ht side (show u ∈ Set.Ioo 0 (2*R) from ⟨hu.1,hu.2.lt_of_ne hn⟩)
  simp only [toward,scaledRay,weightedFn]
  rw [mul_left_comm,he]
  ring

end Mimics.Endpoint

module

public import Mimics.TipGain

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

theorem center_rad (hx : |x| < R) (hy : |y| ≤ R/2) :
    (R-|x|)*R * (3/4*R^2) ≤ (R^2-x^2)*(R^2-y^2) := by
  have hr := (abs_nonneg x).trans_lt hx
  have hh := disk_pos hx
  apply mul_le_mul _ _ (by positivity) hh.le
  · nlinarith [sq_abs x,mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx.le)]
  · nlinarith [sq_abs y,abs_nonneg y]

theorem center_kernel (hx : |x| < R) (hy : |y| ≤ R/2) (hne : x ≠ y) (hn : R ≤ 3*N) :
    √(R-|x|)/(8*√(N:ℝ)) ≤ gain R x y := by
  have hr := (abs_nonneg x).trans_lt hx
  have hp : 0 < (N:ℝ) := by linarith
  have hd := sub_pos.mpr hx
  have he := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hu := disk_pos (hy.trans_lt (half_lt_self hr))
  have hh := mul_pos (disk_pos hx) hu
  have hw : √(R-|x|) / (4*√(N:ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity),sqrt_le_iff,mul_pow,sq_sqrt hp.le]
    exact ⟨by positivity,by linarith [abs_nonneg x]⟩
  have hs := arsinh_lower (by positivity) hw
  rw [show √(R-|x|) / (4*√(N:ℝ)) / 2 = √(R-|x|) / (8*√(N:ℝ)) by ring] at hs
  apply hs.trans
  rw [gain,arsinh_le_arsinh,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,sq_sqrt hd.le,sq_sqrt hp.le,sq_sqrt hh.le]
  have h1 : |x-y|^2 ≤ 4*R^2 := by
    have hh : |x-y| ≤ 2*R := by linarith [abs_sub x y]
    nlinarith [abs_nonneg (x-y)]
  calc
    _ ≤ (R-|x|)*(R^2*(4*R^2)) := by gcongr
    _ ≤ ((R-|x|)*R*(3/4*R^2))*(4^2*(N:ℝ)) := by
      have hg := mul_le_mul_of_nonneg_left hn (show 0 ≤ 4*(R-|x|)*R^3 by positivity)
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (center_rad hx hy) (by positivity)

theorem center_segment (hk : 2 ≤ K) (n : ℕ) :
    let p := gridline K (n-n/2)
    let q := gridline K (n-n/2+(2*(n/2)+1))
    0 ≤ p ∧ p ≤ q ∧ q ≤ 2*radius n K ∧
      ∀ u ∈ Set.Icc p q, |u-radius n K| ≤ radius n K/2 := by
  have hn : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have hh : 2 ≤ (K:ℝ) := by exact_mod_cast hk
  refine ⟨by unfold gridline;positivity,grid_le (by omega) K,?_,?_⟩
  · unfold gridline radius
    rw [Nat.cast_add,Nat.cast_sub (by omega : n/2 ≤ n)]
    push_cast;linarith
  · intro u hu
    unfold gridline radius at *
    obtain ⟨hl,hr⟩ := hu
    rw [Nat.cast_sub (by omega : n/2 ≤ n)] at hl
    rw [Nat.cast_add,Nat.cast_sub (by omega : n/2 ≤ n)] at hr
    push_cast at hr
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end Mimics.Endpoint

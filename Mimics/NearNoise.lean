module

public import Mimics.ShellSum
public import Mimics.ShellError
public import Mimics.FarNoise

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

theorem near_noise (h : ComponentData N n K H c C b e v)
    (side : Bool) (hd : 1 ≤ d) (hd' : d ≤ 8*N) (hdr : d ≤ radius n K)
    (hi : IntervalIntegrable (gainFn (radius n K) d (errorField n K side e v)) volume 0 (2*d)) :
    |∫ u in (0:ℝ)..2*d, gainFn (radius n K) d (errorField n K side e v) u| ≤
      24*nearCoeff N K C d := by
  have hd0 := zero_lt_one.trans_le hd
  have hc := error_const_pos K h.pos
  have hs := scale_one N d
  have ha : 0 ≤ nearCoeff N K C d := by unfold nearCoeff;positivity
  have hl := ordered_interval hi le_rfl hd0.le (show d ≤ 2*d by linarith)
  have hr := ordered_interval hi hd0.le (show d ≤ 2*d by linarith) le_rfl
  have h1 : Tendsto (fun j => d-width d j) atTop (𝓝 d) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=d)).sub (width_limit d)
  have h2 : Tendsto (fun j => d+width d j) atTop (𝓝 d) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=d)).add (width_limit d)
  have hleft := shell_sum ha hl (fun j => d-width d j) (by simp [width])
    (fun j => by
      rw [Set.uIcc_of_le hd0.le]
      exact ⟨sub_nonneg.mpr (width_le hd0 j),sub_le_self _ (width_pos hd0 j).le⟩)
    h1 (fun j => (pair_shell h side hd hd' hdr j).1)
  have hright := shell_sum ha hr.symm (fun j => d+width d j) (by simp [width,two_mul])
    (fun j => by
      rw [Set.uIcc_of_ge (show d ≤ 2*d by linarith)]
      exact ⟨le_add_of_nonneg_right (width_pos hd0 j).le,by linarith [width_le hd0 j]⟩)
    h2 (fun j => (pair_shell h side hd hd' hdr j).2)
  rw [intervalIntegral.integral_symm,abs_neg] at hright
  rw [←intervalIntegral.integral_add_adjacent_intervals hl hr]
  exact (abs_add_le _ _).trans ((add_le_add hleft hright).trans_eq (by ring))

theorem interior_error (h : ComponentData N n K H c C b e v)
    (hk : K < N) (hx : |x| < radius n K) (hd : 1 ≤ radius n K - |x|) :
    let R := radius n K
    let d := R - |x|
    |∫ y, noise n K e v y * gain R x y ∂innerVol R| ≤
      2312*errorConst K C*√d*tailScale N d := by
  let d := radius n K - |x|
  have hdr : d ≤ radius n K := sub_le_self _ (abs_nonneg x)
  have h8 : d ≤ 8*N := by linarith [radius_le h.large.upper hk,Nat.cast_nonneg (α:=ℝ) N]
  have ht : 0 ≤ 2*d := by unfold d;linarith
  have hu : 2*d ≤ 2*radius n K := by linarith
  obtain ⟨side,he⟩ := interior_tip hx
  obtain ⟨hi,hp⟩ := gain_push hx he (components_bdd h).2
  have h1 := ordered_interval hi le_rfl ht hu
  have h2 := ordered_interval hi ht hu le_rfl
  dsimp only
  rw [hp,←intervalIntegral.integral_add_adjacent_intervals h1 h2]
  apply (abs_add_le _ _).trans
  exact (add_le_add (near_noise h side hd h8 hdr h1) (far_noise h side hd hdr)).trans_eq
    (by unfold nearCoeff;ring)

end Mimics.Endpoint

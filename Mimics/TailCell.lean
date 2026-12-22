module

public import Mimics.RootWeight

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

theorem face_bound (hw : ∀ j < Cuts.len n, |w j| ≤ A)
    (hj : j < Cuts.len n) (side : Bool) : |Cuts.face (Cuts.len n) side w j| ≤ A := by
  rw [Cuts.face,ite_eq_left hj]
  apply hw;unfold Cuts.rotate;split <;> omega

theorem grid_pos (hj : 1 ≤ j) (K : ℕ) : 1 ≤ gridline K j := by
  unfold gridline
  exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast hj)

theorem cell_weight_gap (hj : 1 ≤ j) (K : ℕ)
    (hu : u ∈ Set.Ioc (gridline K j) (gridline K (j+1))) :
    |1/√u-Cuts.invRoot j| ≤ Cuts.invRoot j-Cuts.invRoot (j+(K+1)) := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  have h1 : (j:ℝ) ≤ u := le_trans (le_add_of_nonneg_left (by positivity)) hu.1.le
  have h2 : u ≤ (↑(j+(K+1):ℕ):ℝ) := by
    apply hu.2.trans_eq
    unfold gridline;push_cast;ring
  have hv := one_div_le_one_div_of_le (sqrt_pos.mpr hp) (sqrt_le_sqrt h1)
  unfold Cuts.invRoot
  rw [abs_of_nonpos (sub_nonpos.mpr hv),neg_sub]
  exact sub_le_sub_left (one_div_le_one_div_of_le (sqrt_pos.mpr (hp.trans_le h1)) (sqrt_le_sqrt h2)) _

theorem tail_cell (ha : 0 ≤ A) (hw : ∀ j < Cuts.len n, |w j| ≤ A)
    (hj : 1 ≤ j) (hd : j < Cuts.len n) (K : ℕ) (side : Bool) :
    |(∫ u in gridline K j..gridline K (j+1), weightedFn (inward n K side w) u)
      - Cuts.face (Cuts.len n) side w j / √(j:ℝ)| ≤
      A*(Cuts.invRoot j-Cuts.invRoot (j+(K+1))) := by
  have ht := interval_inward ha hw K side
  have h0 := grid_pos hj K
  have h1 := grid_pos (by omega : 1 ≤ j+1) K
  have hi := weight_interval (ht _ _) (zero_lt_one.trans_le h0) (zero_lt_one.trans_le h1)
  let c := Cuts.face (Cuts.len n) side w j
  have he : (∫ _ : ℝ in gridline K j..gridline K (j+1), c/√(j:ℝ)) = c/√(j:ℝ) := by
    rw [intervalIntegral.integral_const,grid_next,add_sub_cancel_left,one_smul]
  change |(∫ u in gridline K j..gridline K (j+1), weightedFn (inward n K side w) u) - c/√(j:ℝ)| ≤ _
  rw [←he,←intervalIntegral.integral_sub hi intervalIntegrable_const,←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C:=
    A*(Cuts.invRoot j-Cuts.invRoot (j+(K+1)))) ?_).trans_eq
  · rw [grid_next,add_sub_cancel_left,abs_one,mul_one]
  rw [Set.uIoc_of_le (grid_le (Nat.le_succ j) K)]
  filter_upwards [single_inward hd K side w] with u hu ht'
  rw [Real.norm_eq_abs,weightedFn,hu ht']
  have he' : c/√u-c/√(j:ℝ) = c*(1/√u-Cuts.invRoot j) := by unfold Cuts.invRoot;ring
  rw [he',abs_mul]
  exact mul_le_mul (face_bound hw hd side) (cell_weight_gap hj K ht') (abs_nonneg _) ha

end Mimics.Endpoint

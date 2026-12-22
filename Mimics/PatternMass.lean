module

public import Mimics.Projection
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
/-! A positive formula for a mixed occupied/vacant determinant. -/
noncomputable section
open Matrix Finset
open scoped Matrix
namespace Mimics.FiniteLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}

theorem odds_pos (hk : K.PosDef) (hc : (1 - K).PosDef) :
    (K * (1 - K)⁻¹).PosDef := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hc.isUnit
  have he : K * (1 - K)⁻¹ = K + K * (1 - K)⁻¹ * Kᴴ := by
    have hh := congrArg (fun A => K * A) (nonsing_inv_mul (1 - K) hu)
    simp only [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one] at hh
    rw [hk.isHermitian.eq]
    exact sub_eq_iff_eq_add.mp hh
  rw [he]
  exact hk.add_posSemidef (hc.inv.posSemidef.mul_mul_conjTranspose_same K)

theorem atom_factor (hc : (1 - K).PosDef) (S : Finset ι) :
    atom K S = (1 - K).det * minor (K * (1 - K)⁻¹) S := by
  let L := K * (1 - K)⁻¹
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hc.isUnit
  have hl : L * (1 - K) = K := by
    rw [show L = K * (1-K)⁻¹ from rfl, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have he : rows K ∅ S = rows L Sᶜ S * (1 - K) := by
    ext i j
    by_cases h : i ∈ S
    · simpa only [Matrix.mul_apply, rows, Matrix.of_apply, notMem_empty, mem_compl, h,
        not_true_eq_false, ite_false, ite_true] using (congrFun (congrFun hl i) j).symm
    · have ht := congrFun (congrFun (Matrix.one_mul (1 - K)) i) j
      simpa only [Matrix.mul_apply, rows, Matrix.of_apply, notMem_empty, mem_compl, h,
        not_false_eq_true, ite_false, ite_true] using ht.symm
  rw [atom, he, Matrix.det_mul, fixed_rows, mul_comm]

theorem atom_pos (hk : K.PosDef) (hc : (1 - K).PosDef) (S : Finset ι) :
    0 < atom K S := by
  rw [atom_factor hc]
  exact mul_pos hc.det_pos ((odds_pos hk hc).submatrix Subtype.val_injective).det_pos

theorem generating_factor (hc : (1 - K).PosDef) (Z : Matrix ι ι ℝ) :
    (1 - K + Z * K).det = (1 - K).det * (1 + Z * (K * (1 - K)⁻¹)).det := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hc.isUnit
  rw [mul_comm, ← Matrix.det_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc Z,
      Matrix.mul_assoc K, nonsing_inv_mul _ hu, Matrix.mul_one]

end Mimics.FiniteLaw

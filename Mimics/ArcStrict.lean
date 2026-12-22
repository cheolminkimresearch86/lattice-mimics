module

public import Mimics.ArcEnergy
public import Mimics.MixingBlocks

@[expose] public section
/-! Both spectral arcs have strictly positive finite Gram forms. The second
arc is a modulated copy of the arc of width 1-a. -/
noncomputable section
open Matrix Real
open scoped Matrix
namespace Mimics.Arc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def block (a : ℝ) (s : ι → ℤ) : Matrix ι ι ℝ :=
  .of fun i j => Kernel a (s i) (s j)

omit [Fintype ι] [DecidableEq ι] in
theorem hermitian (a : ℝ) (s : ι → ℤ) : (block a s).IsHermitian := by
  ext i j
  exact Binary.kernel_symm _ _ _

omit [DecidableEq ι] in
theorem lower {a : ℝ} (ha : 0 < a) (s : ι → ℤ) (hs : Function.Injective s) :
    (block a s).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (hermitian a s)
  intro c hc
  have he := mul_pos ha (strict_energy ha s hs c hc)
  rw [energy_formula] at he
  convert he using 1
  change ∑ i, c i * (∑ j, Kernel a (s i) (s j) * c j) = _
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Binary.kernel_symm, Kernel, mul_sub]
  ring

theorem offdiag {a : ℝ} (ha : 0 < a) {i j : ℤ} (h : i ≠ j) :
    Kernel a i j = sin (π * (a * ((i : ℝ) - j))) / (π * ((i : ℝ) - j)) := by
  have hz : (i : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  rw [Kernel, Work2.sineKernel_of_ne_zero (mul_ne_zero ha.ne' hz)]
  field_simp

theorem parity_product (i j : ℤ) : (-1 : ℝ) ^ (i - j) = (-1 : ℝ) ^ i * (-1 : ℝ) ^ j := by
  rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), div_eq_mul_inv, ← _root_.inv_zpow, inv_neg_one]

theorem parity_square (i : ℤ) : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
  rw [← parity_product, sub_self, zpow_zero]

theorem complement_entry {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (i j : ℤ) :
    (if i = j then 1 else 0) - Kernel a i j =
      (-1 : ℝ) ^ i * Kernel (1-a) i j * (-1 : ℝ) ^ j := by
  by_cases hij : i = j
  · subst j
    rw [mul_right_comm, parity_square, one_mul]
    simp [Kernel]
  rw [ite_eq_right hij, zero_sub, offdiag ha.1 hij, offdiag (sub_pos.mpr ha.2) hij]
  have he : π * ((1-a) * ((i : ℝ) - j)) =
      ((↑(i-j) : ℝ) * π - π * (a * ((i : ℝ)-j))) := by push_cast; ring
  rw [he, Real.sin_int_mul_pi_sub, mul_right_comm ((-1:ℝ) ^ i),
    ← parity_product]
  have hu := parity_square (i-j)
  rw [← mul_div_assoc, mul_neg, ← mul_assoc ((-1:ℝ) ^ (i-j)), hu, one_mul, neg_div]

theorem upper {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (s : ι → ℤ) (hs : Function.Injective s) :
    (1 - block a s).PosDef := by
  let D := diagonal fun i => (-1 : ℝ) ^ s i
  have he : 1 - block a s = D * block (1-a) s * Dᴴ := by
    have hd : Dᴴ = D := by
      ext i j
      by_cases h : i = j <;> simp [D, h, eq_comm]
    rw [hd]
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, block, of_apply,
      D, mul_diagonal, diagonal_mul]
    simpa only [hs.eq_iff] using complement_entry ha (s i) (s j)
  rw [he]
  apply (lower (sub_pos.mpr ha.2) s hs).mul_mul_conjTranspose_same
  intro x y heq
  funext i
  have hi := congrFun heq i
  simp only [D, vecMul_diagonal] at hi
  exact mul_right_cancel₀ (zpow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) hi

end Mimics.Arc

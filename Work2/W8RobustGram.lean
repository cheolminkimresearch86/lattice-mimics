module

public import Work2.Model
public import Work2.SineFourier
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
-- L2 port. Limit tactic imports without changing proof bodies.
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Measurability
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Quantitative cancellation of the two diagonal blocks in the four-point
sine determinant of Appendix A. All statements below apply to real
coordinates, with no lattice hypothesis. -/
namespace Work2.W8

private theorem bilinear_le (x y z : ℝ) (hz : |z| ≤ 1) :
    |2*z*x*y| ≤ x^2+y^2 := by
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h := mul_le_mul_of_nonneg_right hz (mul_nonneg (abs_nonneg x) (abs_nonneg y))
  nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]

private theorem minor_square_le (b c d e : ℝ) (hb : |b|≤1) (hc : |c|≤1)
    (hd : |d|≤1) (he : |e|≤1) :
    (b*e-c*d)^2 ≤ b^2+c^2+d^2+e^2 := by
  have small (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) : 2*(x*y)^2 ≤ x^2+y^2 := by
    have hxs : x^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hys : y^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hy 2
    nlinarith [mul_le_mul_of_nonneg_right hxs (sq_nonneg y),mul_le_mul_of_nonneg_left hys (sq_nonneg x)]
  nlinarith [small b e hb he,small c d hc hd,sq_nonneg (b*e+c*d)]

/-- The signed block discrepancy contains six bilinear cross terms and
one determinant minor. Its absolute value is bounded by four times the
sum of the squared cross-block entries. -/
theorem four_gram_bound (a b c d e f : ℝ) (ha : |a|≤1) (hb : |b|≤1) (hc : |c|≤1)
    (hd : |d|≤1) (he : |e|≤1) (hf : |f|≤1) :
    |(!![1,a,b,c; a,1,d,e; b,d,1,f; c,e,f,1] : Matrix (Fin 4) (Fin 4) ℝ).det -
        (1-a^2)*(1-f^2)| ≤ 4*(b^2+c^2+d^2+e^2) := by
  have hp : (!![1,a,b,c; a,1,d,e; b,d,1,f; c,e,f,1] : Matrix (Fin 4) (Fin 4) ℝ).det -
      (1-a^2)*(1-f^2) =
      (b*e-c*d)^2-(b^2+c^2+d^2+e^2)+
      (2*a*b*d) -(2*(a*f)*b*e)-(2*(a*f)*c*d)+(2*a*c*e)+(2*f*b*c)+(2*f*d*e) := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove]
    ring
  have haF : |a*f| ≤ 1 := by rw [abs_mul]; simpa only [one_mul] using mul_le_mul ha hf (abs_nonneg _) zero_le_one
  have hm := minor_square_le b c d e hb hc hd he
  obtain ⟨h₁,h₂⟩ := abs_le.mp (bilinear_le b d a ha)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (bilinear_le b e (a*f) haF)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (bilinear_le c d (a*f) haF)
  obtain ⟨h₇,h₈⟩ := abs_le.mp (bilinear_le c e a ha)
  obtain ⟨h₉,h₁₀⟩ := abs_le.mp (bilinear_le b c f hf)
  obtain ⟨h₁₁,h₁₂⟩ := abs_le.mp (bilinear_le d e f hf)
  rw [hp]
  exact abs_le.mpr ⟨by linarith [sq_nonneg (b*e-c*d)], by linarith [sq_nonneg b,sq_nonneg c,sq_nonneg d,sq_nonneg e]⟩

/-- The factorized product of the two order-two densities is subtracted
before estimating the four-point contribution to the variance. -/
theorem sineDensity_block_bound (x : Model.Coordinates 4) :
    let S := fun i j : Fin 4 => sineKernel (x i-x j)
    |Model.sineDensity x - (1-(S 0 1)^2)*(1-(S 2 3)^2)| ≤
      4*((S 0 2)^2+(S 0 3)^2+(S 1 2)^2+(S 1 3)^2) := by
  dsimp only
  let S := fun i j : Fin 4 => sineKernel (x i-x j)
  have sym (i j : Fin 4) : S j i = S i j := by
    change sineKernel (x j-x i) = _
    rw [←neg_sub (x i) (x j), sineKernel_neg]
  have diag (i : Fin 4) : S i i=1 := by simp [S]
  have hM : (fun i j : Fin 4 => S i j) = !![1,S 0 1,S 0 2,S 0 3;
      S 0 1,1,S 1 2,S 1 3; S 0 2,S 1 2,1,S 2 3; S 0 3,S 1 3,S 2 3,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact diag _ | exact sym _ _
  unfold Model.sineDensity
  change |(Matrix.det (fun i j => S i j))-_| ≤ _
  rw [hM]
  exact four_gram_bound _ _ _ _ _ _ (abs_sineKernel_le_one _) (abs_sineKernel_le_one _)
    (abs_sineKernel_le_one _) (abs_sineKernel_le_one _) (abs_sineKernel_le_one _) (abs_sineKernel_le_one _)

#print axioms four_gram_bound
#print axioms sineDensity_block_bound
end Work2.W8

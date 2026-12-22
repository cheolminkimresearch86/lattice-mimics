module

public import Mimics.DoubleCross
public import Mimics.JointFourier

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Work2 Matrix
variable {r : ℕ}

def rows (x : Coordinates r) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => sineKernel (x i - x j)

theorem connected_kernel (hr : 0 < r) (z : Coordinates (r+r)) :
    ∃ i j : Fin r,
      |sineDensity z - sineDensity (front z)*sineDensity (back z)| ≤
        ((r+r).factorial:ℝ) * |sineKernel (front z i - back z j)|^2 := by
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let w (p : Fin r × Fin r) := |sineKernel (front z p.1 - back z p.2)|
  obtain ⟨p,_,hp⟩ := exists_max_image univ w univ_nonempty
  let A := (rows z).submatrix finSumFinEquiv finSumFinEquiv
  let D := fromBlocks (rows (front z)) 0 0 (rows (back z))
  let s : Fin r ⊕ Fin r → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  have ha (i j) : |A i j| ≤ 1 := abs_sineKernel_le_one _
  have hc (i j) (h : s i ≠ s j) : |A i j| ≤ w p := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact (h rfl).elim
      | inr j => exact hp (i,j) (mem_univ _)
    | inr i =>
      cases j with
      | inl j =>
        change |sineKernel (back z i - front z j)| ≤ _
        rw [← sineKernel_neg,neg_sub]
        exact hp (j,i) (mem_univ _)
      | inr j => exact (h rfl).elim
  have hz (i j) (h : s i ≠ s j) : D i j = 0 := by
    cases i <;> cases j <;> first | rfl | exact (h rfl).elim
  have he (i j) (h : s i = s j) : D i j = A i j := by
    cases i <;> cases j <;> first | rfl | contradiction
  have hh := crossing_det s A D ha hc hz he
  unfold A D at hh
  rw [det_submatrix_equiv_self,det_fromBlocks_zero₂₁,Fintype.card_sum,Fintype.card_fin] at hh
  exact ⟨p.1,p.2,hh⟩

theorem connected_bound (hr : 0 < r) (F : SchwartzMap (Coordinates r) ℂ)
    (t u : ℝ) (z : Coordinates (r+r)) :
    (1+|t-u|)^2 *
      ‖joint F t u z * (sineDensity z:ℂ) -
        joint F t u z * ((sineDensity (front z)*sineDensity (back z):ℝ):ℂ)‖ ≤
      (((r+r).factorial:ℝ) * (4 * cost F^2)) *
        (radial (shift (front z) t) * radial (shift (back z) u)) := by
  obtain ⟨i,j,h⟩ := connected_kernel hr z
  have hp := separated F (front z) (back z) i j t u _
    (abs_nonneg _) (abs_sineKernel_le_one _) (sinc_decay _)
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    (sq_nonneg _)).trans ?_
  unfold joint
  rw [norm_mul,Complex.norm_conj]
  convert mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg ((r+r).factorial) : (0:ℝ) ≤ _) using 1 <;> ring

end Mimics.Alignment

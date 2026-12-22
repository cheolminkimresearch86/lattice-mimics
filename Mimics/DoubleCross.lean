module

public import Mimics.SplitVolume

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem return_edge (side : ι → ℕ) (σ : Equiv.Perm ι)
    (i : ι) (h : side (σ i) ≠ side i) : ∃ j, j ≠ i ∧ side (σ j) ≠ side j := by
  by_contra! he
  have hs := Equiv.sum_comp σ side
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ side (mem_univ i)] at hs
  have heq : ∑ j ∈ univ.erase i, side (σ j) = ∑ j ∈ univ.erase i, side j :=
    sum_congr rfl fun j hj => he j (mem_erase.mp hj).1
  rw [heq] at hs
  exact h (Nat.add_left_cancel hs)

theorem crossing_prod (side : ι → ℕ) (A D : Matrix ι ι ℝ) {q : ℝ}
    (ha : ∀ i j, |A i j| ≤ 1) (hc : ∀ i j, side i ≠ side j → |A i j| ≤ q)
    (hz : ∀ i j, side i ≠ side j → D i j = 0)
    (he : ∀ i j, side i = side j → D i j = A i j) (σ : Equiv.Perm ι) :
    |(∏ i, A (σ i) i) - ∏ i, D (σ i) i| ≤ q^2 := by
  by_cases h : ∀ i, side (σ i) = side i
  · rw [prod_congr rfl (fun i _ => he _ _ (h i)),sub_self,abs_zero]
    exact sq_nonneg _
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj,hj'⟩ := return_edge side σ i hi
  rw [prod_eq_zero (f := fun k => D (σ k) k) (mem_univ i) (hz _ _ hi),sub_zero,abs_prod]
  refine (prod_le_prod_of_subset_of_le_one₀ (f := fun k => |A (σ k) k|) (subset_univ {i,j})
    (fun k _ => abs_nonneg _) (fun k _ _ => ha _ _)).trans ?_
  rw [prod_pair hj.symm,sq]
  exact mul_le_mul (hc _ _ hi) (hc _ _ hj') (abs_nonneg _) ((abs_nonneg _).trans (hc _ _ hi))

theorem crossing_det (side : ι → ℕ) (A D : Matrix ι ι ℝ) {q : ℝ}
    (ha : ∀ i j, |A i j| ≤ 1) (hc : ∀ i j, side i ≠ side j → |A i j| ≤ q)
    (hz : ∀ i j, side i ≠ side j → D i j = 0)
    (he : ∀ i j, side i = side j → D i j = A i j) :
    |A.det - D.det| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * q^2 := by
  rw [Matrix.det_apply',Matrix.det_apply',← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have heq : (Nat.factorial (Fintype.card ι) : ℝ) * q^2 =
      ∑ _σ : Equiv.Perm ι, q^2 := by simp [Fintype.card_perm]
  rw [heq]
  apply sum_le_sum
  intro σ _
  rw [← mul_sub,abs_mul]
  have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [hs,one_mul]
  exact crossing_prod side A D ha hc hz he σ

end Mimics.Alignment

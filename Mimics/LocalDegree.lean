module

public import Mimics.QuadScale

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t s n D : ℕ} {γ : ℝ}


def width (γ : ℝ) (M k : ℕ) := ⌊γ*M / (k:ℝ)^(5/4:ℝ)⌋₊
def modesUsed (γ : ℝ) (M n : ℕ) := ∑ i ∈ range n, width γ M (i+1)

theorem fourth_root_four (x : ℝ) (hx : 0 ≤ x) : (x ^ (1/4:ℝ))^4 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem fourth_root_five (x : ℝ) (hx : 0 ≤ x) : (x ^ (1/4:ℝ))^5 = x ^ (5/4:ℝ) := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem quarter_step (k : ℕ) (hk : 0 < k) :
    1 / ((k:ℝ)+1)^(5/4:ℝ) ≤ 4 / (k:ℝ)^(1/4:ℝ) - 4 / ((k:ℝ)+1)^(1/4:ℝ) := by
  let x := (k:ℝ)^(1/4:ℝ)
  let y := ((k:ℝ)+1)^(1/4:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hl : x ≤ y := rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hh : y^4 - x^4 = 1 := by
    unfold x y
    rw [fourth_root_four _ (by positivity), fourth_root_four _ (by positivity)]
    ring
  have hu : 1 ≤ 4*(y-x)*y^3 := by
    calc
      _ = (y-x)*(y^3+x*y^2+x^2*y+x^3) := by linear_combination -hh
      _ ≤ (y-x)*(y^3+y*y^2+y^2*y+y^3) := by gcongr
      _ = _ := by ring
  rw [← fourth_root_five _ (by positivity)]
  change 1/y^5 ≤ 4/x - 4/y
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hu hy.le]

theorem quarter_sum (n : ℕ) :
    ∑ i ∈ range n, 1 / ((i:ℝ)+1)^(5/4:ℝ) ≤ 5 := by
  have hh (k : ℕ) (hk : 0 < k) :
      ∑ i ∈ range k, 1 / ((i:ℝ)+1)^(5/4:ℝ) ≤ 5 - 4/(k:ℝ)^(1/4:ℝ) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k = 0
      · subst k; norm_num
      rw [sum_range_succ,Nat.cast_succ]
      linarith [ih (by omega),quarter_step k (by omega)]
  by_cases hn : n = 0
  · subst n; simp
  exact (hh n (by omega)).trans (sub_le_self _ (by positivity))

theorem budget (hg : 0 ≤ γ) (M n : ℕ) : (modesUsed γ M n:ℝ) ≤ 5*γ*M := by
  rw [modesUsed,Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ range n, γ*M * (1 / ((i:ℝ)+1)^(5/4:ℝ)) := by
      refine sum_le_sum fun i _ => ?_
      rw [width,mul_one_div,← Nat.cast_add_one]
      exact Nat.floor_le (by positivity)
    _ = γ*M * ∑ i ∈ range n, 1 / ((i:ℝ)+1)^(5/4:ℝ) := (mul_sum ..).symm
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (quarter_sum n) (by positivity : 0 ≤ γ*M)]

end Mimics.Quad

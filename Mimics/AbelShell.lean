module

public import Mimics.AbelBlock

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t n : ℕ} {A B : ℝ} {f w F : ℕ → ℝ}


theorem double_quarter {a : ℕ} (ha : 0 < a) :
    10 * (a:ℝ)^(1/4:ℝ) ≤ 9 * ((a+a:ℕ):ℝ)^(1/4:ℝ) := by
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [mul_pow,mul_pow,fourth_root_four _ (by positivity),fourth_root_four _ (by positivity)]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) a]

theorem shell_rec (hb : 0 ≤ B) {a : ℕ} (ha : 0 < a) (hn : a+n ≤ M)
    (h : ∀ i ≥ a, ∀ k ≤ i, i+k ≤ M →
      |block f i k| ≤ B / (i:ℝ)^(1/4:ℝ)) :
    |block f a n| ≤ 10*B / (a:ℝ)^(1/4:ℝ) := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases he : n ≤ a
    · exact (h a le_rfl n he hn).trans (by gcongr; linarith)
    have ht := ih (n-a) (by omega) (a:=a+a) (by omega) (by omega)
      (fun i hi k hk h' => h i (by omega) k hk h')
    have hp : 10*B / ((a+a:ℕ):ℝ)^(1/4:ℝ) ≤ 9*B / (a:ℝ)^(1/4:ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right (double_quarter ha) hb]
    have hh : block f a n = block f a a + block f (a+a) (n-a) := by
      rw [← block_add, Nat.add_sub_of_le (by omega : a ≤ n)]
    rw [hh]
    refine (abs_add_le _ _).trans ((add_le_add (h a le_rfl a le_rfl (by omega))
      (ht.trans hp)).trans ?_)
    exact le_of_eq (by ring)

def Controlled (A : ℝ) (f : ℕ → ℝ) (M : ℕ) :=
  ∀ n ≤ M, |block f 0 n| ≤ radius A n

theorem radius_mono (ha : 0 ≤ A) {i k : ℕ} (hk : i ≤ k) : radius A i ≤ radius A k := by
  unfold radius
  gcongr

theorem control_piece {a : ℕ} (ha : 0 ≤ A) (h : Controlled A f M) (hn : a+n ≤ M)
    {k : ℕ} (hk : k ≤ n) :
    |block f a k| ≤ 2*radius A (a+n) := by
  have hh := block_add f 0 a k
  rw [zero_add] at hh
  rw [eq_sub_of_add_eq' hh.symm]
  refine (abs_sub _ _).trans ?_
  linarith [(h (a+k) (by omega)).trans (radius_mono ha (show a+k ≤ a+n by omega)),
    (h a (by omega)).trans (radius_mono ha (show a ≤ a+n by omega))]

theorem radius_bound (ha : 0 ≤ A) {k : ℕ} (h : (1:ℝ)+n ≤ 5*k) :
    radius A n ≤ 5*A*(k:ℝ)^(3/4:ℝ) := by
  have hh := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 3/4)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hh
  have hk := hh.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity))
  unfold radius
  linarith [mul_le_mul_of_nonneg_left hk ha]

end Mimics.Quad

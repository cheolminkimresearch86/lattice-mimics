module

public import Work2.Core
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The sine kernel in the Fourier normalization of Sections 1 and 3:
the argument of the sine is π times the physical displacement. -/

namespace Work2

noncomputable def sineKernel (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)

noncomputable def halfSine (m : ℤ) : ℝ := sineKernel ((m : ℝ) / 2)

@[simp] theorem sineKernel_zero : sineKernel 0 = 1 := by
  simp [sineKernel]

theorem sineKernel_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    sineKernel x = Real.sin (Real.pi * x) / (Real.pi * x) := by
  simp [sineKernel, hx]

@[simp] theorem sineKernel_neg (x : ℝ) : sineKernel (-x) = sineKernel x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [sineKernel, hx, mul_neg]

@[simp] theorem halfSine_zero : halfSine 0 = 1 := by
  simp [halfSine]

@[simp] theorem halfSine_neg (m : ℤ) : halfSine (-m) = halfSine m := by
  simp [halfSine, neg_div]

theorem halfSine_even_zero (m : ℤ) (hm : m ≠ 0) (he : m % 2 = 0) :
    halfSine m = 0 := by
  let k : ℤ := m / 2
  have hmk : m = 2 * k := by dsimp [k]; omega
  have hreal : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hmk
  have hx : (m : ℝ) / 2 ≠ 0 := div_ne_zero (by exact_mod_cast hm) (by norm_num)
  have harg : Real.pi * ((m : ℝ) / 2) = (k : ℝ) * Real.pi := by
    rw [hreal]
    ring
  rw [halfSine, sineKernel_of_ne_zero hx, harg, Real.sin_int_mul_pi, zero_div]

theorem halfSine_odd_ne_zero (m : ℤ) (ho : m % 2 = 1) : halfSine m ≠ 0 := by
  have hm : m ≠ 0 := by omega
  have hx : (m : ℝ) / 2 ≠ 0 := div_ne_zero (by exact_mod_cast hm) (by norm_num)
  rw [halfSine, sineKernel_of_ne_zero hx]
  apply div_ne_zero _ (mul_ne_zero Real.pi_ne_zero hx)
  intro hsin
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hc : (k : ℝ) * Real.pi = ((m : ℝ) / 2) * Real.pi :=
    hk.trans (mul_comm _ _)
  have hhalf : (k : ℝ) = (m : ℝ) / 2 := mul_right_cancel₀ Real.pi_ne_zero hc
  have hreal : (m : ℝ) = 2 * (k : ℝ) := by linarith
  have hint : m = 2 * k := by exact_mod_cast hreal
  omega

theorem halfSine_zero_iff (m : ℤ) : halfSine m = 0 ↔ m ≠ 0 ∧ m % 2 = 0 := by
  constructor
  · intro h
    constructor
    · rintro rfl
      simp at h
    · by_contra he
      exact halfSine_odd_ne_zero m (by omega) h
  · rintro ⟨hm, he⟩
    exact halfSine_even_zero m hm he

theorem halfSine_triangle_distinct_zero (i j k : ℤ)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    triangleKernel halfSine i j k = 0 :=
  triangle_distinct_zero halfSine halfSine_even_zero i j k hij hik hjk

theorem halfSine_triangle_nonneg (i j k : ℤ) :
    0 ≤ triangleKernel halfSine i j k :=
  triangle_nonneg halfSine halfSine_zero halfSine_neg halfSine_even_zero i j k

theorem halfSine_triangle_double_odd_positive (i k : ℤ)
    (ho : (k - i) % 2 = 1) : 0 < triangleKernel halfSine i i k :=
  triangle_double_odd_positive halfSine halfSine_zero halfSine_odd_ne_zero i k ho

@[simp] theorem halfSine_triangle_same (i : ℤ) :
    triangleKernel halfSine i i i = 1 := by
  simp [triangleKernel]

#print axioms Work2.sineKernel_zero
#print axioms Work2.sineKernel_of_ne_zero
#print axioms Work2.sineKernel_neg
#print axioms Work2.halfSine_zero
#print axioms Work2.halfSine_neg
#print axioms Work2.halfSine_even_zero
#print axioms Work2.halfSine_odd_ne_zero
#print axioms Work2.halfSine_zero_iff
#print axioms Work2.halfSine_triangle_distinct_zero
#print axioms Work2.halfSine_triangle_nonneg
#print axioms Work2.halfSine_triangle_double_odd_positive
#print axioms Work2.halfSine_triangle_same

end Work2

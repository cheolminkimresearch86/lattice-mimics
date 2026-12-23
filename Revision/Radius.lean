module
public import Revision.Dilation

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset
open scoped ENNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 700000
variable {X : Measure Config} {R : ℝ}

theorem factorial_series (m : ℕ) (z : ℝ) :
    HasSum (fun n : ℕ => z^n * (m.descFactorial n:ℝ) / n.factorial) ((1+z)^m) := by
  have he (n : ℕ) : z^n * (m.descFactorial n:ℝ) / n.factorial = z^n * (m.choose n:ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    field_simp
  simp_rw [he]
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  simp only [mem_range] at hn
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]

theorem factorial_major {A z : ℝ} (hA : 0 ≤ A) (hz : 0 < z) (n : ℕ) :
    z^n * ((n:ℝ)*A)^n / n.factorial ≤ (z*(Real.exp 1*A))^n := by
  have he := Real.pow_div_factorial_le_exp (n:ℝ) (Nat.cast_nonneg n) n
  rw [show Real.exp (n:ℝ) = Real.exp 1 ^ n by rw [←Real.exp_nat_mul,mul_one]] at he
  simp only [mul_pow]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ z^n*A^n by positivity)]

/-- S11. A common open radius for every translate, using the same original envelope. -/
theorem translated_radius (h : KLaw X) (g : Envelope 1 R)
    {z : ℝ} (hz : 0 < z) (hu : z < 1/(Real.exp 1*g.mass)) (c t : ℝ) :
    Integrable (fun C : Config => (1+z)^localN C (c+t-R) (c+t+R)) X := by
  let _ := h.1
  have hm := g.mass_nn
  have hm' : 0 < g.mass := hm.lt_of_ne (by
    intro he;rw [← he,mul_zero,div_zero] at hu;linarith)
  let a := c+t-R
  let b := c+t+R
  let f (n : ℕ) (C : Config) := z^n * falling a b n C / n.factorial
  have hf (n) (C) : 0 ≤ f n C := by unfold f falling;positivity
  have hi (n : ℕ) : Integrable (f n) X ∧
      (∫ C, f n C ∂X) ≤ (z*(Real.exp 1*g.mass))^n := by
    by_cases hn : n=0
    · subst n;simp [f,falling]
    obtain ⟨hj,hb⟩ := translated_factorial h g c t (Nat.pos_of_ne_zero hn)
    refine ⟨(hj.const_mul _).div_const _,?_⟩
    unfold f
    rw [integral_div,integral_const_mul]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (pow_nonneg hz.le n))
      (by positivity)).trans (factorial_major hm hz n)
  have hs : Summable (fun n => ∫ C, f n C ∂X) := Summable.of_nonneg_of_le
    (fun n => integral_nonneg (hf n)) (fun n => (hi n).2)
    (summable_geometric_of_lt_one (by positivity) ((lt_div_iff₀ (by positivity)).mp hu))
  have he (C : Config) : ENNReal.ofReal ((1+z)^localN C a b) =
      ∑' n, ENNReal.ofReal (f n C) := by
    have ha : HasSum (fun n => f n C) ((1+z)^localN C a b) := factorial_series _ _
    rw [←ha.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun n => hf n C) ha.summable]
  have hmeas := (measurable_of_countable (fun n : ℕ => (1+z)^n)).comp (measurable_localN a b)
  refine ⟨hmeas.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  change (∫⁻ C, ENNReal.ofReal ‖(1+z)^localN C a b‖ ∂X) < ∞
  simp_rw [Real.norm_of_nonneg (pow_nonneg (by positivity : 0 ≤ 1+z) _),he]
  rw [lintegral_tsum (f:=fun n C => ENNReal.ofReal (f n C))
    (fun n => (hi n).1.aemeasurable.ennreal_ofReal)]
  have hi' (n) := ofReal_integral_eq_lintegral_ofReal (hi n).1 (ae_of_all _ (hf n))
  simp_rw [←hi']
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hf n)) hs]
  exact ENNReal.ofReal_lt_top

end Mimics.HalfTest

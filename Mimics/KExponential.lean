module

public import Mimics.KConstant

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

variable {X : Measure Config}

theorem exp_major {A : ℝ} (hA : 0 < A) (n : ℕ) :
    ((1/2 : ℝ)/(A*Real.exp 1))^n * (2*(A*n)^n) / n.factorial ≤ 2*(1/2:ℝ)^n := by
  have he := Real.pow_div_factorial_le_exp (n:ℝ) (Nat.cast_nonneg n) n
  rw [show Real.exp (n:ℝ) = Real.exp 1 ^ n by rw [←Real.exp_nat_mul,mul_one]] at he
  calc
    _ = 2*(1/2:ℝ)^n * (((n:ℝ)^n / n.factorial) / Real.exp 1 ^ n) := by
      rw [div_pow,mul_pow,mul_pow]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr he)

theorem local_exponential (h : KLaw X) (s t : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ Integrable (fun C => Real.exp (δ*C.realCount (Set.Icc s t))) X := by
  let _ := h.1
  obtain ⟨A,hA,hu⟩ := local_power h s t
  let δ := (1/2 : ℝ)/(A*Real.exp 1)
  have hd : 0 < δ := by unfold δ;positivity
  let f (C : Config) := C.realCount (Set.Icc s t)
  have hf : Measurable f := Config.measurable_realCount measurableSet_Icc
  have hn (C) : 0 ≤ f C := ENNReal.toReal_nonneg
  let g (n : ℕ) (C : Config) := (δ*f C)^n / n.factorial
  have hg (n : ℕ) (C) : 0 ≤ g n C := by unfold g;have := hn C;positivity
  have hi (n : ℕ) : Integrable (g n) X ∧ (∫ C, g n C ∂X) ≤ 2*(1/2:ℝ)^n := by
    by_cases hx : n = 0
    · subst n
      simp [g]
    obtain ⟨hj,hm,_⟩ := hu n (Nat.pos_of_ne_zero hx)
    have he : g n = fun C => δ^n * f C ^ n / n.factorial := by funext C; unfold g;rw [mul_pow]
    rw [he]
    refine ⟨(hj.const_mul _).div_const _,?_⟩
    rw [integral_div,integral_const_mul]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (pow_nonneg hd.le n))
      (by positivity)).trans (exp_major hA n)
  have hs : Summable (fun n => ∫ C, g n C ∂X) := Summable.of_nonneg_of_le
    (fun n => integral_nonneg (hg n)) (fun n => (hi n).2)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 2)
  have he (C : Config) : ENNReal.ofReal (Real.exp (δ*f C)) = ∑' n, ENNReal.ofReal (g n C) := by
    have ha : HasSum (fun n => g n C) (Real.exp (δ*f C)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    rw [←ha.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun n => hg n C) ha.summable]
  refine ⟨δ,hd,(hf.const_mul δ).exp.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  change (∫⁻ C, ENNReal.ofReal ‖Real.exp (δ*f C)‖ ∂X) < ∞
  simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le,he]
  rw [lintegral_tsum (f:=fun n C => ENNReal.ofReal (g n C))
    (fun n => (hi n).1.aemeasurable.ennreal_ofReal)]
  have hi' (n) := ofReal_integral_eq_lintegral_ofReal (hi n).1 (ae_of_all _ (hg n))
  simp_rw [←hi']
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hg n)) hs]
  exact ENNReal.ofReal_lt_top

end Mimics.HalfTest

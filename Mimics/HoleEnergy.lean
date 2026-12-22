module

public import Mimics.HoleDecay

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
open Work2 Real
open scoped FourierTransform
open Work2.Cutoffs
variable {d s : ℝ} {n : ℕ}

theorem mass_pos (hd : 0 < d) (hs : 0 < s) (hn : d*((n:ℝ)+2)*s = 1) :
    0 < ∫ x, mass d s n x := by
  apply integral_pos_of_integrable_nonneg_ne_zero (x := 0) (mass_cont _ _ _)
    (mass_int hd s n) (fun x => mass_nn _ _ _ x)
  have hp (j : ℝ) (hj : 0 < j) (ht : j < n+2) : sin (π*(d*(0-j*s))) ≠ 0 := by
    have hlt : d*(j*s) < 1 := by
      rw [← mul_assoc]
      exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ht hd) hs).trans_eq hn
    rw [zero_sub,mul_neg,mul_neg,sin_neg]
    exact neg_ne_zero.mpr (sin_pos_of_pos_of_lt_pi (by positivity)
      (mul_lt_of_lt_one_right pi_pos hlt)).ne'
  have hv : strand d s 2 n 0 ≠ 0 := by
    unfold strand
    refine prod_ne_zero_iff.mpr fun i hi => hp _ (by positivity) ?_
    push_cast
    have hi' : (i:ℝ) < n := by exact_mod_cast mem_range.mp hi
    linarith
  have hw : sineKernel (d*(0-s)) ≠ 0 := by
    have h := hp 1 one_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [one_mul,← cancel_root] at h
    exact right_ne_zero_of_mul h
  simp only [mass,mul_zero,sineKernel_zero,one_pow,one_mul]
  exact mul_ne_zero (pow_ne_zero _ hw) (pow_ne_zero _ hv)

def weight (d s : ℝ) (n : ℕ) (δ x : ℝ) :=
  drift d s n x - ((π*d)^2 * δ * (s+δ)) * mass d s n x

theorem weight_int (hd : 0 < d) (s : ℝ) (n : ℕ) (δ : ℝ) :
    Integrable (weight d s n δ) :=
  (drift_int hd s n).sub ((mass_int hd s n).const_mul _)

theorem weight_neg (hd : 0 < d) (hs : 0 < s) (hn : d*((n:ℝ)+2)*s = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ x, weight d s n δ x) < 0 := by
  unfold weight
  rw [integral_sub (drift_int hd s n) ((mass_int hd s n).const_mul _),
    integral_const_mul,drift_zero hd hs hn]
  exact sub_neg.mpr (mul_pos (by positivity) (mass_pos hd hs hn))


theorem cutoff_limit {f : ℝ → ℝ} (hi : Integrable f) :
    Tendsto (fun e : ℝ => ∫ x, f x * chi (e*x)) (𝓝 0) (𝓝 (∫ x, f x)) := by
  have hc : Continuous chi := by
    have h := Complex.continuous_re.comp chiTest.continuous
    simpa only [Function.comp_def,chiTest_apply, Complex.ofReal_re] using h
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall fun e => hi.aestronglyMeasurable.mul
      ((hc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)) ?_ hi.norm ?_
  · refine Eventually.of_forall fun e => ae_of_all _ fun x => ?_
    rw [norm_mul,Real.norm_eq_abs (chi _),abs_of_nonneg (chi_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (chi_le_one _)
  · refine ae_of_all _ fun x => ?_
    have h : Continuous (fun e => f x * chi (e*x)) :=
      continuous_const.mul (hc.comp (continuous_id.mul continuous_const))
    simpa [chi_zero] using h.tendsto 0

end Mimics.Hole

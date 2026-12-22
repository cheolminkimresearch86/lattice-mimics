module

public import Mimics.HoleDifference

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
open Work2 Real
open scoped FourierTransform
variable {d s : ℝ} {n : ℕ}

theorem unit_sq {x : ℝ} (h : |x| ≤ 1) : x^2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem sinc_int (hd : 0 < d) : Integrable (fun x => sineKernel (d*x)^2) := by
  simpa only [div_inv_eq_mul,mul_comm] using
    W8.integrable_sineKernel_sq.comp_div (inv_ne_zero hd.ne')

theorem mass_int (hd : 0 < d) (s : ℝ) (n : ℕ) : Integrable (mass d s n) := by
  refine (sinc_int hd).mono' (mass_cont _ _ _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mass_nn _ _ _ _),mass]
  exact (mul_le_of_le_one_right (by positivity) (unit_sq (strand_bound _ _ _ _ _))).trans
    (mul_le_of_le_one_right (sq_nonneg _) (unit_sq (abs_sineKernel_le_one _)))

theorem drift_int (hd : 0 < d) (s : ℝ) (n : ℕ) : Integrable (drift d s n) := by
  have hc : Continuous (drift d s n) := by
    unfold drift
    exact Continuous.mul (by fun_prop) (mass_cont d s n)
  refine ((sinc_int hd).add ((sinc_int hd).comp_sub_right s)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have he : drift d s n x =
      (sin (π*(d*x)) * sin (π*(d*(x-s))) * strand d s 2 n x ^ 2) *
      (sineKernel (d*x) * sineKernel (d*(x-s))) := by
    rw [← cancel_root,← cancel_root,drift,mass]
    ring
  rw [he,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (strand d s 2 n x))]
  have h1 := mul_le_of_le_one_right (abs_nonneg (sin (π*(d*x)))) (abs_sin_le_one (π*(d*(x-s))))
  have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ |sin (π*(d*x))| * |sin (π*(d*(x-s)))|)
    (unit_sq (strand_bound d s 2 n x))
  refine (mul_le_of_le_one_left (abs_nonneg _) (h2.trans (h1.trans (abs_sin_le_one _)))).trans ?_
  rw [abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|sineKernel (d*x)| - |sineKernel (d*(x-s))|),
    sq_abs (sineKernel (d*x)),sq_abs (sineKernel (d*(x-s)))]


theorem flux_cont (d s : ℝ) (n : ℕ) : Continuous (flux d s n) :=
  (continuous_id.mul ((continuous_sineKernel.comp
    (by fun_prop : Continuous fun x : ℝ => d*x)).pow 2)).mul ((strand_cont _ _ _ _).pow 2)

theorem flux_square (hd : 0 < d) (s : ℝ) (n : ℕ) :
    Integrable (fun x => flux d s n x ^ 2) := by
  have hp : 0 < (π*d)^2 := by positivity
  refine ((sinc_int hd).const_mul ((π*d)^2)⁻¹).mono'
    ((flux_cont _ _ _).pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),← div_eq_inv_mul,le_div_iff₀ hp]
  have he : flux d s n x ^ 2 * (π*d)^2 =
      sineKernel (d*x)^2 * sin (π*(d*x))^2 * (strand d s 1 (n+1) x ^ 2)^2 := by
    rw [← cancel_root,flux];ring
  rw [he]
  have hu := unit_sq (strand_bound d s 1 (n+1) x)
  have hu' := pow_le_pow_left₀ (sq_nonneg _) hu 2
  rw [one_pow] at hu'
  exact (mul_le_of_le_one_right (by positivity) hu').trans
    (mul_le_of_le_one_right (sq_nonneg _) (unit_sq (abs_sin_le_one _)))

theorem drift_zero (hd : 0 < d) (hs : 0 < s) (hn : d*((n:ℝ)+2)*s = 1) :
    (∫ x, drift d s n x) = 0 := by
  have hi : Integrable (fun x => flux d s n (x-s) - flux d s n x) := by
    simp_rw [flux_diff hn]
    exact (drift_int hd s n).const_mul _
  have he := cancel s (flux_cont d s n) (flux_square hd s n) hi
  simp_rw [flux_diff hn,integral_const_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hs.ne'

end Mimics.Hole

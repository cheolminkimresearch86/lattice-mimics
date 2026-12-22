module

public import Mimics.Poisson
public import Work2.PairReference

@[expose] public section
/-! A single sinc edge consumes half a band at each endpoint.
This is the all-coordinate analogue of W17 PairQuadrature. -/
noncomputable section
open Work2 Work2.Model MeasureTheory Set Filter
namespace Mimics.Sampling

variable {r : ℕ}

def delta (d t : ℝ) (i j : Fin r) : Coordinates r :=
  fun k => (if k = i then t*d else 0) - (if k = j then t*d else 0)

def charge (d : ℝ) (k i j : Fin r) : ℝ :=
  (if k = i then d/2 else 0) + (if k = j then d/2 else 0)

theorem delta_bound {d t : ℝ} (hd : 0 ≤ d) (ht : t ∈ Ioc (-(1/2):ℝ) (1/2))
    (i j k : Fin r) : |delta d t i j k| ≤ charge d k i j := by
  have hu : |t*d| ≤ d/2 := by
    rw [abs_mul, abs_of_nonneg hd]
    have := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨ht.1.le,ht.2⟩) hd
    linarith
  unfold delta charge
  apply (abs_sub _ _).trans
  exact add_le_add (by split <;> first | exact hu | simp) (by split <;> first | exact hu | simp)

theorem shift_modulation (d t : ℝ) (i j : Fin r) (x ξ : Coordinates r) :
    osc x (ξ - delta d t i j) =
      modulation t (d * (x i - x j)) * osc x ξ := by
  have he : ∑ k, x k * (ξ - delta d t i j) k =
      ∑ k, x k * ξ k - (x i * (t*d) - x j * (t*d)) := by
    simp only [Pi.sub_apply, delta, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [osc, he, modulation, osc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

def attach (d : ℝ) (i j : Fin r) (f : Coordinates r → ℂ) (x : Coordinates r) :=
  f x * (sineKernel (d * (x i - x j)) : ℂ)

theorem attach_cont {f : Coordinates r → ℂ} (hf : Continuous f) (d : ℝ) (i j : Fin r) :
    Continuous (attach d i j f) := by unfold attach; fun_prop

theorem attach_int {f : Coordinates r → ℂ} (hf : Continuous f) (hi : Integrable f)
    (d : ℝ) (i j : Fin r) : Integrable (attach d i j f) := by
  refine hi.norm.mono' (attach_cont hf d i j).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [attach, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_sineKernel_le_one _)

theorem attach_fourier {f : Coordinates r → ℂ} (hf : Continuous f) (hi : Integrable f)
    (d : ℝ) (i j : Fin r) (ξ : Coordinates r) :
    Work2.Model.fourier (attach d i j f) ξ =
      ∫ t, Work2.Model.fourier f (ξ - delta d t i j) ∂bandMeasure := by
  let G (t : ℝ) (x : Coordinates r) :=
    f x * modulation t (d * (x i - x j)) * osc x ξ
  have hm : Continuous (Function.uncurry G) := by unfold G Function.uncurry modulation osc; fun_prop
  have hp : Integrable (Function.uncurry G) (bandMeasure.prod volume) := by
    refine ((integrable_const (1:ℝ) (μ := bandMeasure)).mul_prod hi.norm).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp [Function.uncurry, G, osc_norm]
  calc
    _ = ∫ x, ∫ t, G t x ∂bandMeasure := by
      apply integral_congr_ae
      filter_upwards with x
      rw [show (∫ t, G t x ∂bandMeasure) =
        f x * (∫ t, modulation t (d * (x i - x j)) ∂bandMeasure) * osc x ξ
        by simp only [G, integral_mul_const, integral_const_mul], box_modulation]
      rfl
    _ = ∫ t, (∫ x, G t x) ∂bandMeasure := (integral_integral_swap hp).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      unfold Work2.Model.fourier
      apply integral_congr_ae
      filter_upwards with x
      change G t x = f x * osc x _
      rw [shift_modulation]
      exact mul_assoc _ _ _

end Mimics.Sampling

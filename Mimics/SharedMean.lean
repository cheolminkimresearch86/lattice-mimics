module

public import Mimics.SharedBound

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
variable {X : Measure Config} [IsProbabilityMeasure X] {r : ℕ} {B : ℝ}

theorem scale_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    {g : Ω → ℝ} (hg : Integrable g μ) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ᵐ ω ∂μ, d * ‖f ω‖ ≤ g ω) :
    d * ‖∫ ω, f ω ∂μ‖ ≤ ∫ ω, g ω ∂μ := by
  have hf : ∀ᵐ ω ∂μ, ‖d • f ω‖ ≤ g ω := by
    simpa only [norm_smul,Real.norm_of_nonneg hd] using h
  simpa only [integral_smul,norm_smul,Real.norm_of_nonneg hd] using
    norm_integral_le_of_norm_le hg hf

theorem shared_mean (hB : 0 < B) (hr : 0 < r) (h : AtOrder B X r)
    (h2 : AtOrder B X (r+r)) (g : Envelope B 1) (F : SchwartzMap (Coordinates r) ℂ) (t u : ℝ)
    (hi : Integrable (fun C : Config => C.factorialSum (joint F t u)) X) :
    (1+|t-u|)^2 * ‖(∫ C, stat F t C * conj (stat F u C) ∂X) -
      ∫ C, C.factorialSum (joint F t u) ∂X‖ ≤ 4 * cost F^2 * cap g (r+r) := by
  have hm : Integrable (fun C => stat F t C * conj (stat F u C)) X :=
    (stat_L2 hB hr h h2 F t).integrable_mul (stat_L2 hB hr h h2 F u).star
  have ha := square_moment hr h2 g t
  have hb := square_moment hr h2 g u
  have hp : Integrable (fun C => loadAt r t C * loadAt r u C) X := ha.1.integrable_mul hb.1
  have hw : (∫ C, loadAt r t C * loadAt r u C ∂X) ≤ cap g (r+r) := by
    have ha' := (memLp_two_iff_integrable_sq_norm ha.1.aestronglyMeasurable).mp ha.1
    have hb' := (memLp_two_iff_integrable_sq_norm hb.1.aestronglyMeasurable).mp hb.1
    have hh : ∀ C, 2 * (loadAt r t C * loadAt r u C) ≤
        ‖loadAt r t C‖^2 + ‖loadAt r u C‖^2 := by
      intro C
      rw [Real.norm_of_nonneg (load_nonneg _ _ _),Real.norm_of_nonneg (load_nonneg _ _ _)]
      nlinarith [sq_nonneg (loadAt r t C - loadAt r u C)]
    have he := integral_mono (hp.const_mul 2) (ha'.add hb') hh
    simp only [Pi.add_apply] at he
    rw [integral_const_mul,integral_add ha' hb'] at he
    linarith [ha.2,hb.2]
  rw [← integral_sub hm hi]
  refine (scale_norm (hp.const_mul (4 * cost F^2)) (sq_nonneg _) ?_).trans ?_
  · filter_upwards [load_finite hB hr h t, load_finite hB hr h u] with C ht hu
    exact joint_shared F C t u ht hu
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hw (by positivity)

end Mimics.Alignment

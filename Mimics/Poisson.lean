module

public import Mimics.Torus

@[expose] public section
/-! Multidimensional Poisson summation at arbitrary offset in the exact
one-term case. Only integrability, a summable decay bound, continuity and
vanishing of the nonzero lattice coefficients are used. -/
noncomputable section
open MeasureTheory UnitAddTorus Work2.Model
namespace Mimics.Sampling

variable {r : ℕ}

def osc (x ξ : Coordinates r) : ℂ :=
  Complex.exp (((-2 * Real.pi * ∑ i, x i * ξ i : ℝ) : ℂ) * Complex.I)

theorem osc_norm (x ξ : Coordinates r) : ‖osc x ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem character (k : Sites r) (x : Coordinates r) :
    mFourier (-k) (tor x) = osc x (vec k) := by
  change (∏ i, _root_.fourier ((-k) i) ((x i : ℝ) : UnitAddCircle)) = _
  simp only [fourier_coe_apply, osc, vec, Pi.neg_apply, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem spectrum {f : Coordinates r → ℂ} (hi : Integrable f)
    {H : ContinuousMap (UnitAddTorus (Fin r)) ℂ}
    (he : ∀ x, H (tor x) = periodize f x) (k : Sites r) :
    mFourierCoeff H k = Work2.Model.fourier f (vec k) := by
  let g (x : Coordinates r) := f x * osc x (vec k)
  have hg : Integrable g := hi.norm.mono'
    (hi.aestronglyMeasurable.mul
      (show Continuous (fun x => osc x (vec k)) by unfold osc; fun_prop).aestronglyMeasurable)
    (ae_of_all _ fun x => by simp [g, osc_norm])
  rw [mFourierCoeff_eq_integral _ _ 0]
  simp only [Pi.zero_apply, zero_add]
  change (∫ x in cube r, mFourier (-k) (tor x) • H (tor x)) = ∫ x, g x
  rw [← unfold_integral hg]
  apply integral_congr_ae
  filter_upwards with x
  rw [he, smul_eq_mul, mul_comm, periodize, ← tsum_mul_right]
  refine tsum_congr fun j => ?_
  simp only [g, ← character, tor_z]

theorem poisson {f : Coordinates r → ℂ} (hf : Continuous f) (hi : Integrable f)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C * radial x)
    (hz : ∀ k : Sites r, k ≠ 0 → Work2.Model.fourier f (vec k) = 0)
    (x : Coordinates r) :
    HasSum (fun j : Sites r => f (x + vec j)) (∫ t, f t) := by
  obtain ⟨H,he⟩ := descends hf hc hb
  have h0 (k : Sites r) (hk : k ≠ 0) : mFourierCoeff H k = 0 :=
    (spectrum hi he k).trans (hz k hk)
  have hs : Summable (mFourierCoeff H) :=
    summable_of_ne_finset_zero (s := {0}) (fun i hi => h0 _ (by simpa using hi))
  have heq := (hasSum_mFourier_series_apply_of_summable hs (tor x)).tsum_eq
  rw [tsum_eq_single 0 (fun i hi => by rw [h0 i hi, zero_smul]), mFourier_zero,
    ContinuousMap.one_apply, smul_eq_mul, mul_one, spectrum hi he, he] at heq
  have hg : Work2.Model.fourier f (vec 0) = ∫ t, f t := by
    simp [Work2.Model.fourier, vec]
  rw [← hg, heq]
  exact (series_bound hc hb x).hasSum

end Mimics.Sampling

module

public import Work2.TripleEnvelope
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Passage from bounded cutoff tests to the unsmoothed triple in Section 3.
The transfer theorem consumes correlation equalities for the regularized tests. -/

open MeasureTheory Filter
open scoped Topology

namespace Work2

@[continuity, fun_prop] theorem continuous_sineKernel : Continuous sineKernel := by
  have hs : ∀ x, sineKernel x = dslope Real.sin 0 (Real.pi * x) := by
    intro x
    by_cases hx : x = 0
    · simp [hx, dslope_same, Real.deriv_sin]
    · simp [sineKernel_of_ne_zero hx, dslope_of_ne Real.sin (mul_ne_zero Real.pi_ne_zero hx),
        slope_def_field]
  simp_rw [show sineKernel = fun x => dslope Real.sin 0 (Real.pi*x) from funext hs]
  have h : Continuous (dslope Real.sin 0) := by
    rw [← continuousOn_univ, continuousOn_dslope Filter.univ_mem]
    exact ⟨Real.continuous_sin.continuousOn, (Real.hasDerivAt_sin 0).differentiableAt⟩
  exact h.comp (continuous_const.mul continuous_id)

noncomputable def realTriple (r : ℝ) (z : ℝ × ℝ) : ℝ :=
  sineKernel (r*z.1) * sineKernel (r*z.2) * sineKernel (r*(z.1-z.2))

noncomputable def cutoffTriple (r ε : ℝ) (χ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  realTriple r z * χ (ε*z.1, ε*z.2)

private lemma cutoffTriple_pointwise {r ε : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1))
    (he : Tendsto ε atTop (𝓝 0)) {χ : ℝ × ℝ → ℝ} (hc : Continuous χ) (hχ : χ 0 = 1)
    (z : ℝ × ℝ) :
    Tendsto (fun n => cutoffTriple (r n) (ε n) χ z) atTop (𝓝 (realTriple 1 z)) := by
  have H : Continuous (fun p : ℝ × ℝ => cutoffTriple p.1 p.2 χ z) := by
    unfold cutoffTriple realTriple
    fun_prop
  simpa [Function.comp_def,cutoffTriple, hχ, show ((0:ℝ), (0:ℝ)) = (0 : ℝ × ℝ) from rfl] using
    (H.tendsto ((1,0) : ℝ × ℝ)).comp (hr.prodMk_nhds he)

private lemma cutoff_weight_bound (r ε : ℝ) (hr : 1/2 ≤ r) (χ : ℝ × ℝ → ℝ)
    {B C : ℝ} (hB : ∀ z, |χ z| ≤ B) {v : ℝ} (hv : |v| ≤ C) (z : ℝ × ℝ) :
    ‖cutoffTriple r ε χ z * v‖ ≤ (8*B*C) * tripleEnvelope z.1 z.2 := by
  rw [Real.norm_eq_abs, abs_mul, cutoffTriple, abs_mul]
  have h := abs_scaled_triangle_le r z.1 z.2 hr
  change |realTriple r z| ≤ _ at h
  have h₀ : 0 ≤ 8 * tripleEnvelope z.1 z.2 := (abs_nonneg _).trans h
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB z)
  calc
    _ ≤ (8*tripleEnvelope z.1 z.2) * B * C := by gcongr; apply hB
    _ = _ := by ring

/-- All bounded densities and bounded lattice coefficients are allowed. This isolates
strict-band admissibility as the only remaining hypothesis about the regularized tests. -/
theorem transfer_triple_cutoff {r ε : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1))
    (hr' : ∀ n, 1/2 ≤ r n) (he : Tendsto ε atTop (𝓝 0)) {χ : ℝ × ℝ → ℝ}
    (hc : Continuous χ) (hχ : χ 0 = 1) {B C D : ℝ} (hB : ∀ z, |χ z| ≤ B)
    {ρ : ℝ × ℝ → ℝ} (hρ : Measurable ρ) (hC : ∀ z, |ρ z| ≤ C)
    {κ : ℤ × ℤ → ℝ} (hD : ∀ j, |κ j| ≤ D)
    (hmatch : ∀ n, (∑' j : ℤ × ℤ, cutoffTriple (r n) (ε n) χ (((j.1:ℝ)/2), ((j.2:ℝ)/2)) * κ j)
      = ∫ z : ℝ × ℝ, cutoffTriple (r n) (ε n) χ z * ρ z) :
    (∑' j : ℤ × ℤ, realTriple 1 (((j.1:ℝ)/2), ((j.2:ℝ)/2)) * κ j) =
      ∫ z : ℝ × ℝ, realTriple 1 z * ρ z := by
  apply tendsto_nhds_unique (l := (atTop : Filter ℕ))
    (f := fun n => ∑' j : ℤ × ℤ, cutoffTriple (r n) (ε n) χ (((j.1:ℝ)/2), ((j.2:ℝ)/2)) * κ j)
  · apply tendsto_tsum_of_dominated_convergence (summable_tripleEnvelope.mul_left (8*B*D))
    · exact fun j => (cutoffTriple_pointwise hr he hc hχ _).mul_const (κ j)
    · exact Eventually.of_forall fun n j => cutoff_weight_bound _ _ (hr' n) _ hB (hD j) _
  · simp_rw [hmatch]
    apply tendsto_integral_of_dominated_convergence
      (fun z : ℝ × ℝ => (8*B*C) * tripleEnvelope z.1 z.2)
    · intro n
      apply Measurable.aestronglyMeasurable
      unfold cutoffTriple realTriple
      fun_prop
    · exact integrable_tripleEnvelope.const_mul _
    · exact fun n => ae_of_all _ fun z => cutoff_weight_bound _ _ (hr' n) _ hB (hC z) _
    · exact ae_of_all _ fun z => (cutoffTriple_pointwise hr he hc hχ z).mul_const (ρ z)

#print axioms Work2.continuous_sineKernel
#print axioms Work2.transfer_triple_cutoff

end Work2

module

public import Mimics.Cubes

@[expose] public section
/-! Local uniform summability of lattice translates.
The private product-weight argument is adapted from Kim, W17
Work2/FactorialSummability.lean lines 18–29, here with the L2 Tail.weight. -/
noncomputable section
open MeasureTheory Filter Set Topology Work2.Model
namespace Mimics.Sampling
variable {r : ℕ}

theorem product_weight (n : ℕ) :
    Summable (fun x : Sites n => ∏ i, Tail.weight (x i)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).summable_iff.mp
    have h := Tail.weight_summable.mul_of_nonneg ih Tail.weight_nn
      (fun _ => Finset.prod_nonneg (fun _ _ => Tail.weight_nn _))
    apply h.congr
    intro x
    change Tail.weight x.1 * ∏ i, Tail.weight (x.2 i) =
      ∏ i, Tail.weight (Fin.cons (α := fun _ => ℤ) x.1 x.2 i)
    simp [Fin.prod_univ_succ]

theorem summable_radial (r : ℕ) : Summable (fun j : Sites r => radial (vec j)) := by
  apply Summable.of_nonneg_of_le (fun _ => radial_nn _) _ (product_weight r)
  intro j
  refine (radial_product _).trans (Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_)
  intro i _
  simpa [vec] using Tail.point_weight (j i : ℝ)

theorem radial_translate (x z : Coordinates r) {R : ℝ} (hx : ‖x‖ ≤ R) :
    radial (x+z) ≤ (1+R)^(2*r) * radial z := by
  have hR := (norm_nonneg _).trans hx
  have h : 1 + ‖z‖ ≤ (1+R) * (1+‖x+z‖) := by
    have h1 := norm_sub_le (x+z) x
    rw [add_sub_cancel_left] at h1
    nlinarith [mul_nonneg hR (norm_nonneg (x+z))]
  simp only [radial, Real.rpow_neg (show 0 ≤ 1 + ‖x+z‖ by positivity),
    Real.rpow_neg (show 0 ≤ 1 + ‖z‖ by positivity), Real.rpow_natCast, ← one_div,
    mul_one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h _

def periodize (f : Coordinates r → ℂ) (x : Coordinates r) :=
  ∑' j : Sites r, f (x + vec j)

theorem series_bound {f : Coordinates r → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C * radial x) (x : Coordinates r) :
    Summable (fun j : Sites r => f (x + vec j)) := by
  apply Summable.of_norm_bounded (((summable_radial r).mul_left ((1+‖x‖)^(2*r))).mul_left C)
  exact fun j => (hb _).trans (mul_le_mul_of_nonneg_left (radial_translate x (vec j) le_rfl) hc)

theorem continuous_periodize {f : Coordinates r → ℂ} (hf : Continuous f)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C * radial x) : Continuous (periodize f) := by
  rw [continuous_iff_continuousAt]
  intro x
  let R := ‖x‖ + 1
  let U := {y : Coordinates r | ‖y‖ < R}
  have hu : U ∈ 𝓝 x := (isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖x‖ < R by unfold R; linarith)
  have hp : ContinuousOn (periodize f) U := by
    apply continuousOn_tsum (f := fun (j : Sites r) y => f (y + vec j))
      (fun _ => (hf.comp (continuous_id.add continuous_const)).continuousOn)
      (((summable_radial r).mul_left ((1+R)^(2*r))).mul_left C)
    intro j y hy
    exact (hb _).trans (mul_le_mul_of_nonneg_left (radial_translate y (vec j)
      (show ‖y‖ < R from hy).le) hc)
  exact hp.continuousAt hu

end Mimics.Sampling

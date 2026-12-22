module

public import Mimics.ShiftSlope

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {r : ℕ} {a B : ℝ}

theorem test_sub {F G : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) (hg : Box B G) :
    Box B (F-G) := by
  have hi (H : SchwartzMap (Coordinates r) ℂ) (ξ : Coordinates r) :
      Integrable (fun x => H x * oscill x ξ) := by
    apply H.integrable.norm.mono'
    · exact (H.continuous.mul (by unfold oscill; fun_prop)).aestronglyMeasurable
    filter_upwards with x
    simp [oscill,Complex.norm_exp]
  have hs : tsupport (fourier (F-G : SchwartzMap _ ℂ)) ⊆
      tsupport (fourier F) ∪ tsupport (fourier G) := by
    apply closure_minimal _ (hf.1.union hg.1).isClosed
    intro ξ h
    by_contra he
    have hF : fourier F ξ = 0 := image_eq_zero_of_notMem_tsupport (fun ht => he (.inl ht))
    have hG : fourier G ξ = 0 := image_eq_zero_of_notMem_tsupport (fun ht => he (.inr ht))
    apply h
    change (∫ x, (F x - G x) * oscill x ξ) = 0
    simp_rw [sub_mul]
    rw [integral_sub (hi F ξ) (hi G ξ)]
    exact sub_eq_zero.mpr (hF.trans hG.symm)
  refine ⟨(hf.1.union hg.1).of_isClosed_subset (isClosed_tsupport _) hs,?_⟩
  intro ξ h
  exact (hs h).elim (hf.2 _) (hg.2 _)

theorem delta_box {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) (u v : ℝ) :
    Box B (delta F u v) := test_sub (translated_box hf _) (translated_box hf _)

theorem delta_mean (F : SchwartzMap (Coordinates r) ℂ) (u v : ℝ) :
    refMean (delta F u v) = 0 := by
  change (∫ x, (translated F (fun _ => u) x - translated F (fun _ => v) x) * (sineDensity x:ℂ)) = 0
  simp_rw [sub_mul]
  rw [integral_sub (reference_integrable _) (reference_integrable _),
    reference_translate,reference_translate,sub_self]

def prefactor (a : ℝ) (g : Envelope B 1) (r : ℕ) :=
  ((1+a⁻¹)^2 * (4 * cap g (r+r) +
      ((r+r).factorial:ℝ) * 4 * (∫ x, @radial r x)^2) / 4) * weightMass

theorem prefactor_nn (a : ℝ) (g : Envelope B 1) (r : ℕ) :
    0 ≤ prefactor a g r := by
  unfold prefactor cap
  exact mul_nonneg (by positivity) (tsum_nonneg Tail.weight_nn)

theorem bessel_speed (F : SchwartzMap (Coordinates r) ℂ) (g : Envelope B 1)
    {u v : ℝ} (hu : |u| ≤ a) (hv : |v| ≤ a) :
    besselCost a g (delta F u v) ≤ (prefactor a g r * speed F a ^ 2) * |u-v|^2 := by
  have he (G : SchwartzMap (Coordinates r) ℂ) : besselCost a g G = prefactor a g r * cost G ^ 2 := by
    unfold besselCost rowCost covCost refCost prefactor
    ring
  rw [he,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cost_nn _) (delta_cost F hu hv) 2)
    (prefactor_nn _ _ _)

end Mimics.Alignment

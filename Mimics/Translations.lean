module

public import Mimics.Targets
public import Work2.W8CellTensor
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Paper I, §2.1. Based on Kim W17, AlternatingPlane and W8CellTensor.
Translation here acts in physical coordinates. The phase multiplier is
computed directly. The coordinate budget is independent of the order. -/
noncomputable section
open MeasureTheory Set Work2.Model Work2.W8 SchwartzMap
open scoped FourierTransform
namespace Mimics

theorem temperate_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) :
    Function.HasTemperateGrowth (fun x : E => x+z) := by
  apply Function.HasTemperateGrowth.of_fderiv (k:=1) (C:=1+‖z‖)
    (hf := differentiable_id.add_const z)
  · have he : fderiv ℝ (fun x : E => x+z) = fun _ => ContinuousLinearMap.id ℝ E := by
      funext x
      simp
    change Function.HasTemperateGrowth (fderiv ℝ fun x : E => x+z)
    rw [he]
    exact .const _
  · intro x
    change ‖x+z‖ ≤ _
    rw [pow_one]
    nlinarith [norm_add_le x z, mul_nonneg (norm_nonneg x) (norm_nonneg z)]

def translated {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (z : Coordinates n) :
    SchwartzMap (Coordinates n) ℂ :=
  compCLMOfAntilipschitz ℂ (temperate_add_right z) (isometry_add_right z).antilipschitzWith F

@[simp] theorem translated_apply {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (z x : Coordinates n) :
    translated F z x = F (x+z) := rfl


theorem translated_fourier {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    (z ξ : Coordinates n) :
    fourier (translated F z) ξ = fourier F ξ *
      Complex.exp (((2 * Real.pi * ∑ i, z i * ξ i : ℝ) : ℂ) * Complex.I) := by
  unfold Work2.Model.fourier
  rw [← integral_mul_const, ← integral_add_right_eq_self
    (fun x : Coordinates n => (F x * Complex.exp
      (((-2 * Real.pi * ∑ i, x i * ξ i : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((2 * Real.pi * ∑ i, z i * ξ i : ℝ) : ℂ) * Complex.I)) z]
  apply integral_congr_ae
  filter_upwards with x
  rw [translated_apply, mul_assoc (F (x+z)), ← Complex.exp_add]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 2
  push_cast
  ring

theorem translated_box {n : ℕ} {F : SchwartzMap (Coordinates n) ℂ}
    {B : ℝ} (h : Box B F) (z : Coordinates n) : Box B (translated F z) := by
  have hs : tsupport (fourier (translated F z)) ⊆ tsupport (fourier F) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro ξ hx
    apply subset_tsupport
    intro he
    exact hx (by rw [translated_fourier, he, zero_mul])
  exact ⟨h.1.of_isClosed_subset (isClosed_tsupport _) hs, fun _ q => h.2 _ (hs q)⟩

theorem tensor_box (F : SchwartzMap ℝ ℂ) {d B : ℝ}
    (hd : tsupport (𝓕 (F : ℝ → ℂ)) ⊆ Icc (-d) d) (n : ℕ) (hb : d < B) :
    Box B (cellTensor F n) := by
  classical
  let S : Set (Coordinates (n+1)) := univ.pi (fun _ => Icc (-d) d)
  have hS : IsCompact S := isCompact_univ_pi (fun _ => isCompact_Icc)
  have H : tsupport (fourier (cellTensor F n)) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro ξ hξ i _
    by_contra hh
    have hi := image_eq_zero_of_notMem_tsupport (fun ht => hh (hd ht))
    exact hξ (by rw [fourier_cellTensor]; apply Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine ⟨hS.of_isClosed_subset (isClosed_tsupport _) H, ?_⟩
  intro ξ hξ i
  exact lt_of_le_of_lt (abs_le.mpr (H hξ i (mem_univ _))) hb

theorem reference_translate {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (t : ℝ) :
    (∫ x, translated F (fun _ => t) x * (sineDensity x : ℂ)) =
      ∫ x, F x * (sineDensity x : ℂ) := by
  rw [← integral_add_right_eq_self (fun x => F x * (sineDensity x : ℂ)) (fun _ => t)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [translated_apply, sineDensity, Pi.add_apply, add_sub_add_right_eq_sub]

end Mimics

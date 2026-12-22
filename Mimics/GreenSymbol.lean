module

public import Mimics.BatchBand

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
open Work2 Work2.Cutoffs
open scoped FourierTransform ContDiff
variable {a d B θ : ℝ} {u : ℝ → ℂ} {f : SchwartzMap ℝ ℂ}


def symbol (a t : ℝ) : ℂ := 3 - modulation t a - modulation t (-a)

theorem symbol_ne (a t : ℝ) : symbol a t ≠ 0 := by
  intro h
  have he : (3:ℂ) = modulation t (-a) + modulation t a :=
    sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)
  have ht := norm_add_le (modulation t (-a)) (modulation t a)
  rw [←he] at ht
  norm_num at ht

theorem osc_smooth (a : ℝ) : ContDiff ℝ ∞ (fun t => modulation t a) :=
  ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).mul
    contDiff_const)).mul contDiff_const).cexp

theorem symbol_smooth (a : ℝ) : ContDiff ℝ ∞ (symbol a) :=
  (contDiff_const.sub (osc_smooth a)).sub (osc_smooth (-a))

theorem osc_sum (t x r : ℝ) : modulation t (x+r) = modulation t x * modulation t r := by
  unfold modulation
  rw [← Complex.exp_add]
  congr 1
  push_cast;ring

theorem osc_int (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    Integrable (fun t => modulation t x * f t) := by
  refine f.integrable.norm.mono' (((osc_smooth x).continuous.mul f.continuous).aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  simp

theorem green_kernel (a : ℝ) {g : SchwartzMap ℝ ℂ}
    (hd : ∀ t, d < |t| → 𝓕 g t = 0) :
    ∃ f : SchwartzMap ℝ ℂ, (∀ t, d < |t| → 𝓕 f t = 0) ∧
      ∀ x, 3 * f x - f (x+a) - f (x+ -a) = g x := by
  have hc : HasCompactSupport (⇑(𝓕 g : SchwartzMap ℝ ℂ)) := by
    apply isCompact_Icc (a:=-d) (b:=d) |>.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_Icc
    intro x hx
    exact abs_le.mp (le_of_not_gt fun ht => hx (hd x ht))
  let w := schwartzOfCompactSmooth ((⇑(𝓕 g : SchwartzMap ℝ ℂ)) * (symbol a)⁻¹)
    (((𝓕 g).smooth ⊤).mul ((symbol_smooth a).inv (symbol_ne a))) hc.mul_right
  have hw (t) : w t = 𝓕 g t * (symbol a t)⁻¹ := rfl
  refine ⟨𝓕⁻ w,fun t ht => ?_,fun x => ?_⟩
  · rw [FourierTransform.fourier_fourierInv_eq,hw,hd t ht,zero_mul]
  have hx : g x = ∫ t, modulation t x * (𝓕 g) t := by
    rw [←Hole.inv_formula,FourierTransform.fourierInv_fourier_eq]
  rw [hx,Hole.inv_formula,Hole.inv_formula,Hole.inv_formula,←integral_const_mul,
    ←integral_sub ((osc_int w x).const_mul _) (osc_int w (x+a)),
    ←integral_sub (((osc_int w x).const_mul (3:ℂ)).sub' (osc_int w (x+a))) (osc_int w (x+ -a))]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [osc_sum,osc_sum]
  change (3:ℂ) * (modulation t x * w t) - _ - _ = _
  calc
    _ = modulation t x * (w t * symbol a t) := by unfold symbol;ring
    _ = _ := by rw [hw,mul_assoc,inv_mul_cancel₀ (symbol_ne _ _),mul_one]

end Mimics.Pattern

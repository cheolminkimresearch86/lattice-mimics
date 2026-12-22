module

public import Mimics.Envelope

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
open Work2 Real
open scoped FourierTransform
open SchwartzMap Work2.Cutoffs
open scoped LineDeriv

def Width (R : ℝ) (u : ℝ → ℂ) : Prop :=
  ∃ f : SchwartzMap ℝ ℂ, (∀ x, f x = u x) ∧ ∀ ξ : ℝ, R < |ξ| → (𝓕 f) ξ = 0

variable {R : ℝ} {u v : ℝ → ℂ}

theorem Width.sub (h : Width R u) (k : Width R v) : Width R (fun x => u x - v x) := by
  obtain ⟨f,hf,ht⟩ := h
  obtain ⟨g,hg,hs⟩ := k
  exact ⟨f-g,fun x => by simp [hf,hg],fun ξ hx => by
    rw [FourierTransform.fourier_sub];simp [ht ξ hx,hs ξ hx]⟩

theorem Width.scale (h : Width R u) (c : ℂ) : Width R (fun x => c * u x) := by
  obtain ⟨f,hf,ht⟩ := h
  exact ⟨c • f,fun x => by simp [hf],fun ξ hx => by
    rw [FourierTransform.fourier_smul];simp [ht ξ hx]⟩

theorem Width.coord (h : Width R u) : Width R (fun x => (x:ℂ) * u x) := by
  obtain ⟨f,hf,ht⟩ := h
  let w := fun x : ℝ => ⟪x,1⟫_ℝ
  have hw : Function.HasTemperateGrowth w := ((innerSL ℝ).flip (1:ℝ)).hasTemperateGrowth
  refine ⟨smulLeftCLM ℂ w f,fun x => ?_,fun ξ hx => ?_⟩
  · rw [smulLeftCLM_apply hw]
    simp [w,Complex.real_smul,hf]
  · have he : (fun x : ℝ => (𝓕 f) x) =ᶠ[𝓝 ξ] (fun _ => (0:ℂ)) := by
      filter_upwards [(continuous_abs.tendsto ξ).eventually (lt_mem_nhds hx)] with x h
      exact ht x h
    have hd : (∂_{(1:ℝ)} (𝓕 f)) ξ = 0 := by
      rw [lineDerivOp_apply, he.lineDeriv_eq]
      simp [lineDeriv]
    rw [lineDerivOp_fourier_eq,FourierTransform.fourier_smul,smul_apply,smul_eq_mul] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by exact neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))

theorem inv_formula (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    (𝓕⁻ f) x = ∫ t, modulation t x * f t := by
  rw [fourierInv_coe,Real.fourierInv_eq']
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [modulation,RCLike.inner_apply,conj_trivial,smul_eq_mul]
  congr 2
  push_cast
  ring


theorem Width.modulate (h : Width R u) (p : ℝ) :
    Width (R+|p|) (fun x => modulation p x * u x) := by
  obtain ⟨f,hf,ht⟩ := h
  let g := compCLMOfAntilipschitz ℂ (temperate_add_right (-p))
    (isometry_add_right (-p)).antilipschitzWith (𝓕 f)
  refine ⟨𝓕⁻ g,fun x => ?_,fun ξ hx => ?_⟩
  · dsimp only
    rw [inv_formula,← hf]
    have he : f x = ∫ t, modulation t x * (𝓕 f) t := by
      rw [← inv_formula, FourierTransform.fourierInv_fourier_eq]
    rw [he,← integral_const_mul,← integral_add_right_eq_self (fun t => modulation t x * g t) p]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    change modulation (t+p) x * (𝓕 f) (t+p + -p) = _
    dsimp only
    rw [add_neg_cancel_right]
    unfold modulation
    rw [← mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rw [FourierTransform.fourier_fourierInv_eq]
    exact ht (ξ + -p) (by rw [← sub_eq_add_neg];linarith [abs_sub_abs_le_abs_sub ξ p])

theorem taper_width {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    Width (d+e) (fun x => ((sineKernel (d*x)^2 * chi (e*x) : ℝ) : ℂ)) := by
  have hp := half_pos hd
  refine ⟨sincSquareTaper (d/2) e hp he,fun x => ?_,fun ξ h => ?_⟩
  · rw [sincSquareTaper_apply,show 2*(d/2) = d by ring]
  · rw [fourier_coe]
    by_contra hne
    have hw := sincSquareTaper_band (d/2) e hp he (subset_tsupport _ (show ξ ∈ Function.support _ from hne))
    rw [show 2*(d/2) = d by ring] at hw
    exact h.not_ge (abs_le.mpr hw)

end Mimics.Hole

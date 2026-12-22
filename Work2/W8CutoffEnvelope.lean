module

public import Work2.W8KernelDecay

@[expose] public section

/-! Explicit physical envelope for both interval cutoffs in Appendix A.
The value at zero is one, independently of the totalized field inverse. -/
open MeasureTheory Set
namespace Work2.Cutoffs

noncomputable def envelope (γ x : ℝ) : ℝ :=
  if x=0 then 1 else min 1 |x|⁻¹ * min 1 (|γ*x|^2)⁻¹

theorem inverse_box {r : ℝ} (hr : 0 < r) (x : ℝ) :
    inverse (box r) x = ((2*r : ℝ):ℂ) * sineKernel (2*r*x) := by
  let a := 2*r
  have ha : 0<a := by dsimp [a]; linarith
  let F (t : ℝ) := modulation t (a*x) * (box (1/2) t:ℂ)
  have he (t : ℝ) : modulation t x * (box r t:ℂ) = F (t/a) := by
    have hm : modulation (t/a) (a*x) = modulation t x := by
      have hh : 2*Real.pi*(t/a)*(a*x) = 2*Real.pi*t*x := by field_simp <;> ring
      unfold modulation; rw [hh]
    have hI : t/a ∈ Icc (-(1/2):ℝ) (1/2) ↔ t ∈ Icc (-r) r := by
      change -(1/2) ≤ t/a ∧ t/a ≤ 1/2 ↔ _
      rw [le_div_iff₀ ha,div_le_iff₀ ha]
      dsimp [a]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    dsimp only [F]
    rw [hm]
    by_cases h : t ∈ Icc (-r) r
    · simp only [box,indicator_of_mem h,indicator_of_mem (hI.2 h),Pi.one_apply]
    · simp only [box,indicator_of_notMem h,indicator_of_notMem (mt hI.1 h)]
  simp only [inverse,he,Measure.integral_comp_div,abs_of_pos ha]
  change a • inverse (box (1/2)) (a*x) = _
  rw [inverse_halfbox,Complex.real_smul]

theorem inverse_box_decay {r : ℝ} (hr : 0<r) (hu : r ≤ 1/2) {x : ℝ} (hx : x ≠ 0) :
    ‖inverse (box r) x‖ ≤ min 1 |x|⁻¹ := by
  rw [inverse_box hr,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (show 0<2*r by positivity)]
  apply le_min
  · exact (mul_le_of_le_one_right (by positivity) (abs_sineKernel_le_one _)).trans (by linarith)
  · rw [← one_div, le_div_iff₀ (abs_pos.mpr hx)]
    have h := abs_sineKernel_mul_argument_le (2*r*x)
    rw [abs_mul,abs_mul,abs_of_nonneg Real.pi_pos.le,abs_of_pos (show 0<2*r by positivity)] at h
    have hπ : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hπ) (mul_nonneg (abs_nonneg (sineKernel (2*r*x)))
      (mul_nonneg (show 0≤2*r by positivity) (abs_nonneg x)))]

theorem polynomial_window_envelope {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hu : r ≤ 1/2) (x : ℝ) :
    ‖inverse (window (polynomialKernel γ hγ) r) x‖ ≤ envelope γ x := by
  by_cases hx : x=0
  · subst x
    rw [inverse_zero,integral_complex_ofReal,window_integral _ _ hr.le,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤2*r)]
    simp [envelope]; linarith
  rw [inverse_window,norm_mul,inverse_polynomialKernel,envelope,if_neg hx]
  exact mul_le_mul (inverse_box_decay hr hu hx) (polynomial_inverse_decay (mul_ne_zero hγ.ne' hx))
    (norm_nonneg _) (le_min (by norm_num) (by positivity))

theorem edge_inner_envelopes {γ : ℝ} (hγ : 0 < γ) (hu : γ < 1/8) (x : ℝ) :
    ‖inverse (edge (polynomialKernel γ hγ)) x‖ ≤ envelope γ x ∧
    ‖inverse (inner (polynomialKernel γ hγ)) x‖ ≤ envelope γ x :=
  ⟨polynomial_window_envelope hγ (by norm_num) (by norm_num) x,
   polynomial_window_envelope hγ (by linarith) (by linarith) x⟩

theorem envelope_nonneg (γ x : ℝ) : 0 ≤ envelope γ x := by
  unfold envelope; split_ifs <;> positivity

theorem envelope_even (γ x : ℝ) : envelope γ (-x) = envelope γ x := by simp [envelope]

#print axioms inverse_box
#print axioms edge_inner_envelopes
end Work2.Cutoffs

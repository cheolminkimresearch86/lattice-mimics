module

public import Work2.W8Taper
public import Work2.W8SincTaylor
public import Work2.W8RobustSincIntegral
public import Work2.W8CellTensor

@[expose] public section

/-! Explicit one-dimensional majorants for arbitrary local moment order,
Appendix B.1.  Their m-fold products are actual strict Schwartz tests. -/
open MeasureTheory Set SchwartzMap
open scoped FourierTransform ENNReal
noncomputable section
namespace Work2.Arithmetic
open Cutoffs

def momentWeight (m : ℕ) (x : ℝ) : ℝ := 2*sineKernel (x/(2*m))^2 * chi (x/(100*m))

def momentMajorant (m : ℕ) (hm : 0<m) : SchwartzMap ℝ ℂ :=
  (2:ℝ) • sincSquareTaper (1/(4*m)) (1/(100*m)) (by positivity) (by positivity)

theorem momentMajorant_apply (m : ℕ) (hm : 0<m) (x : ℝ) : momentMajorant m hm x=(momentWeight m x:ℂ) := by
  have hp : (m:ℝ)≠0 := by positivity
  simp only [momentMajorant,SchwartzMap.smul_apply,Complex.real_smul,sincSquareTaper_apply,momentWeight,Complex.ofReal_mul,
    show 2*(1/(4*(m:ℝ)))*x=x/(2*m) by field_simp <;> ring,
    show (1/(100*(m:ℝ)))*x=x/(100*m) by ring,mul_assoc]

theorem momentWeight_nonneg (m : ℕ) (x : ℝ) : 0≤momentWeight m x := mul_nonneg (by positivity) (chi_nonneg _)

theorem momentWeight_lower (m : ℕ) (hm : 0<m) {x : ℝ} (hx : |x| ≤ 1/2) : 1≤momentWeight m x := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have h1 : (1:ℝ)≤m := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have h₂ : |x/(2*m)|≤1/4 := by
    rw [abs_div,abs_of_pos (by positivity : 0<2*(m:ℝ)),div_le_iff₀ (by positivity)];linarith
  have h₃ : |x/(100*m)|≤1/200 := by
    rw [abs_div,abs_of_pos (by positivity : 0<100*(m:ℝ)),div_le_iff₀ (by positivity)];linarith
  have hπ : |Real.pi*(x/(2*m))|≤1 := by rw [abs_mul,abs_of_pos Real.pi_pos];nlinarith [mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le, Real.pi_lt_four]
  have hq := pow_le_pow_left₀ (abs_nonneg _) hπ 2
  rw [sq_abs,one_pow] at hq
  have hS : 5/6≤sineKernel (x/(2*m)) := by linarith [sinc_taylor_lower (x/(2*m))]
  have hχ : 24/25≤chi (x/(100*m)) := by
    have hh := (abs_le.mp (chi_error (x/(100*m)))).2
    nlinarith [mul_le_mul_of_nonneg_left h₃ Real.pi_pos.le,Real.pi_lt_four]
  exact (by norm_num : (1:ℝ)≤2*(5/6)^2*(24/25)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5/6) hS 2) (by norm_num)) hχ (by norm_num) (by positivity))

theorem momentMajorant_band (m : ℕ) (hm : 0<m) : tsupport (𝓕 ((momentMajorant m hm):ℝ→ℂ)) ⊆ Icc (-(51/(100*m)):ℝ) (51/(100*m)) := by
  let F := sincSquareTaper (1/(4*m)) (1/(100*m)) (by positivity) (by positivity)
  have hp : (m:ℝ)≠0 := by positivity
  have hb := sincSquareTaper_band (1/(4*m)) (1/(100*m)) (by positivity) (by positivity)
  rw [show 2*(1/(4*(m:ℝ)))+1/(100*m)=51/(100*m) by field_simp <;> ring] at hb
  apply closure_minimal _ isClosed_Icc
  intro ξ hξ
  apply hb
  apply subset_tsupport
  intro h
  apply hξ
  change (fourierTransformCLM ℝ ((2:ℝ) • F)) ξ=0
  rw [map_smul];change (2:ℝ) • (𝓕 (F:ℝ→ℂ) ξ)=0;rw [show 𝓕 (F:ℝ→ℂ) ξ=0 from h,smul_zero]

theorem strict_moment_tensor (n : ℕ) : Model.StrictTest (W8.cellTensor (momentMajorant (n+1) (Nat.succ_pos n)) n) := by
  apply W8.strict_cellTensor _ (momentMajorant_band _ _) n
  have h : ((n+1:ℕ):ℝ)≠0 := by positivity
  calc
    ((n+1:ℕ):ℝ)*(51/(100*((n+1:ℕ):ℝ))) = (51/100:ℝ) := by field_simp <;> ring
    _ < (2:ℝ) := by norm_num

theorem momentWeight_integrable (m : ℕ) (hm : 0<m) : Integrable (momentWeight m) := by
  have hi : Integrable (fun x => (momentMajorant m hm x).re) := (momentMajorant m hm).integrable.re
  simpa only [momentMajorant_apply,Complex.ofReal_re] using hi

theorem momentWeight_integral (m : ℕ) (hm : 0<m) : (∫ x, momentWeight m x) ≤ 4*m := by
  have hp : (0:ℝ)<2*m := by positivity
  have hi := W8.integrable_sineKernel_sq.comp_div hp.ne'
  have h := integral_mono (momentWeight_integrable _ hm) (hi.const_mul 2)
    (fun x => mul_le_of_le_one_right (by positivity : 0≤2*sineKernel (x/(2*m))^2) (chi_le_one (x/(100*m))))
  rw [integral_const_mul,Measure.integral_comp_div (fun t : ℝ => sineKernel t^2) (2*m),W8.integral_sineKernel_sq,
    abs_of_pos hp,smul_eq_mul,mul_one] at h
  linarith

/-- Local occupation is bounded before averaging, including arbitrary multiplicities. -/
theorem count_le_momentMajorant (C : Model.Config) (m : ℕ) (hm : 0<m) (s : ℝ) :
    C.count (Icc (s-1/2) (s+1/2)) ≤ ∑' l : C.Label, ENNReal.ofReal (momentWeight m (l.1-s)) := by
  rw [C.count_eq_labelSum]
  apply ENNReal.tsum_le_tsum
  intro l
  by_cases hx : l.1 ∈ Icc (s-1/2) (s+1/2)
  · rw [indicator_of_mem hx]
    exact (by norm_num : (1:ℝ≥0∞)=ENNReal.ofReal 1) ▸ ENNReal.ofReal_le_ofReal (momentWeight_lower m hm (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩))
  · rw [indicator_of_notMem hx]; exact zero_le

#print axioms momentWeight_lower
#print axioms strict_moment_tensor
#print axioms count_le_momentMajorant
end Work2.Arithmetic

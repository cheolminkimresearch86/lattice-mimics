module
public import Revision.Contrast
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Mimics.Coupling.Derivative
set_option maxHeartbeats 1200000
variable {a : ℝ} {P : Measure Counts} {c : Coeff}

theorem section_by_count (c : Coeff) (N : Counts) :
    Integrable (fun θ => score c θ N) uniform := by
  let _ := Alignment.uniform_phase.1
  refine (integrable_const (ceiling c)).mono'
    ((score_meas c).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  filter_upwards [Alignment.uniform_phase.2] with θ ht
  exact (Real.norm_eq_abs _).le.trans (score_bound c ht N)

theorem density_by_count (c : Coeff) (N : Counts) :
    (∫ θ, density c (θ,N) ∂uniform) = 1 + epsilon c * delta c N := by
  let _ := Alignment.uniform_phase.1
  change (∫ θ, 1 + epsilon c * score c θ N ∂uniform) = _
  rw [integral_add (integrable_const _) ((section_by_count c N).const_mul _),
    integral_const_mul,conditional_score]
  simp

theorem square_integrable [IsFiniteMeasure P] (c : Coeff) :
    Integrable (fun N => delta c N ^ 2) P := by
  simp_rw [sq]
  exact (delta_int c).bdd_mul (delta_meas c).aestronglyMeasurable (ae_of_all _ (delta_bound c))

/-- The expected contrast of the actual derivative tilt. -/
theorem contrast (hp : Sampled a P) (c : Coeff) :
    (∫ N, delta c N ∂(tilt c P).map Prod.snd) =
      epsilon c * ∫ N, (delta c N)^2 ∂P := by
  let _ := hp.1
  let _ := Alignment.uniform_phase.1
  let W (p : Joint) := ENNReal.ofReal (density c p)
  have hm : Measurable W := (density_meas c).ennreal_ofReal
  have ht : ∀ᵐ p ∂uniform.prod P, W p < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun p => (W p).toReal • delta c p.2) =ᵐ[uniform.prod P]
      fun p => delta c p.2 * density c p := by
    filter_upwards [density_ae c P] with p h
    rw [show (W p).toReal = density c p from ENNReal.toReal_ofReal h.le,smul_eq_mul,mul_comm]
  have hi : Integrable (fun p : Joint => delta c p.2 * density c p) (uniform.prod P) :=
    (density_int c P).bdd_mul ((delta_meas c).comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun p => delta_bound c p.2)
  rw [integral_map measurable_snd.aemeasurable (delta_meas c).aestronglyMeasurable]
  change (∫ p, delta c p.2 ∂(uniform.prod P).withDensity W) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm ht,integral_congr_ae he,
    integral_prod_symm _ hi]
  simp_rw [integral_const_mul,density_by_count]
  have hid (x : ℝ) : x * (1 + epsilon c * x) = x + epsilon c*x^2 := by ring
  simp_rw [hid]
  rw [integral_add (delta_int c) ((square_integrable c).const_mul _),
    delta_zero (show P.map (shift (-1)) = P from Binary.reference_stationary hp _),
    integral_const_mul,zero_add]

/-- Physical phase is a times the unit phase. Thus the derivative scales by 1/a. -/
def physicalPulse (a x : ℝ) := phi (x/a)
def physicalScore (a : ℝ) (c : Coeff) (θ : ℝ) (N : Counts) :=
  ∑' j : ℤ, deriv (physicalPulse a) (θ+a*j) * base c (shift j N)

theorem physical_score (ha : 0 < a) (c : Coeff) (θ : ℝ) (N : Counts) :
    physicalScore a c (a*θ) N = score c θ N / a := by
  rw [physicalScore,score,← tsum_div_const]
  apply tsum_congr
  intro j
  have hh := (phi_diff ((a*θ+a*j)/a)).comp (a*θ+a*j)
    ((hasDerivAt_id' (a*θ+a*j)).div_const a)
  have hd : deriv (physicalPulse a) (a*θ+a*j) =
      pulse ((a*θ+a*j)/a)*(1/a) := hh.deriv
  rw [hd,show (a*θ+a*j)/a = θ+j by field_simp,termScore]
  ring

theorem physical_conditional (ha : 0 < a) (c : Coeff) (N : Counts) :
    (∫ θ, physicalScore a c (a*θ) N ∂uniform) = delta c N / a := by
  simp_rw [physical_score ha,integral_div,conditional_score]

theorem physical_density (ha : 0 < a) (c : Coeff) (θ : ℝ) (N : Counts) :
    density c (θ,N) = 1 + (a*epsilon c) * physicalScore a c (a*θ) N := by
  rw [density,jointScore,physical_score ha];field_simp

theorem physical_contrast (ha : a ∈ Ioo (0:ℝ) 1) (hp : Sampled a P)
    (hc : balanced P c) (hn : ∃ S, c S ≠ 0) :
    (∫ N, delta c N ∂(tilt c P).map Prod.snd) =
      (a * epsilon c) / a * (∫ N, delta c N ^ 2 ∂P) ∧
    0 < ∫ N, delta c N ∂(tilt c P).map Prod.snd := by
  rw [contrast hp]
  exact ⟨by rw [mul_div_cancel_left₀ _ ha.1.ne'],mul_pos (epsilon_pos _) (delta_square_pos ha hp hc hn)⟩
end Mimics.Coupling.Derivative

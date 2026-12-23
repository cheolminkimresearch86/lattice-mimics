module
public import Revision.DLaw
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Mimics.Coupling.Derivative
set_option maxHeartbeats 1100000
variable {a : ℝ} {P : Measure Counts} {c : Coeff}

def delta (c : Coeff) (N : Counts) := base c (shift (-1) N) - base c N

theorem cell_integral (j : ℤ) :
    (∫ θ, pulse (θ+j) ∂uniform) =
      (if j = -1 then 1 else 0) - (if j = 0 then 1 else 0) := by
  rw [uniform,restrict_Ico_eq_restrict_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  have h (x : ℝ) : HasDerivAt (fun θ : ℝ => phi (θ+j)) (pulse (x+j)) x := by
    simpa only [mul_one] using! (phi_diff (x+j)).comp x ((hasDerivAt_id' x).add_const (j:ℝ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((pulse_cont.comp (continuous_id.add_const (j:ℝ))).intervalIntegrable _ _),
    zero_add,show 1+(j:ℝ) = ((1+j:ℤ):ℝ) by push_cast;rfl,phi_grid,phi_grid]
  simp [show (1+j=0 ↔ j = -1) by omega]

theorem term_integrable (c : Coeff) (N : Counts) (j : ℤ) :
    Integrable (fun θ => termScore c j θ N) uniform := by
  let _ := Alignment.uniform_phase.1
  apply (integrable_const (termCost c j)).mono'
    (((termScore_meas c j).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact Alignment.uniform_phase.2.mono fun _ ht => termScore_bound c ht j N

theorem conditional_score (c : Coeff) (N : Counts) :
    (∫ θ, score c θ N ∂uniform) = delta c N := by
  let _ := Alignment.uniform_phase.1
  have hs : Summable (fun j => ∫ θ, ‖termScore c j θ N‖ ∂uniform) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
      (cost_summable c)
    intro j
    simpa using integral_mono_ae (term_integrable c N j).norm
      (integrable_const (termCost c j)) (Alignment.uniform_phase.2.mono
        fun _ ht => termScore_bound c ht j N)
  unfold score
  rw [←integral_tsum_of_summable_integral_norm (term_integrable c N) hs,
    tsum_eq_sum (s:={-1,0})]
  · simp [termScore,integral_mul_const,cell_integral,delta,show shift 0 N = N by
      funext i; simp [shift]]
    ring
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [termScore,integral_mul_const,cell_integral,hj.1,hj.2]

theorem delta_meas (c : Coeff) : Measurable (delta c) :=
  ((base_meas c).comp (translateIndices (-1)).measurable).sub (base_meas c)

theorem delta_bound (c : Coeff) (N : Counts) : ‖delta c N‖ ≤ 2*size c := by
  rw [Real.norm_eq_abs,delta,two_mul]
  exact (abs_sub _ _).trans (add_le_add (base_bound _ _) (base_bound _ _))

theorem delta_int [IsFiniteMeasure P] (c : Coeff) : Integrable (delta c) P :=
  (integrable_const _).mono' (delta_meas c).aestronglyMeasurable
    (ae_of_all _ (delta_bound c))

theorem delta_zero [IsFiniteMeasure P] (he : P.map (shift (-1)) = P) :
    (∫ N, delta c N ∂P) = 0 := by
  have mp : MeasurePreserving (shift (-1)) P P := ⟨(translateIndices (-1)).measurable,he⟩
  have hi : Integrable (fun N => base c (shift (-1) N)) P :=
    mp.integrable_comp_of_integrable (base_int c)
  unfold delta
  rw [integral_sub hi (base_int c),← integral_map mp.measurable.aemeasurable
    (base_meas c).aestronglyMeasurable,he,sub_self]

theorem delta_square_pos (ha : a ∈ Ioo (0:ℝ) 1) (hp : Sampled a P)
    (hc : balanced P c) (hn : ∃ S, c S ≠ 0) : 0 < ∫ N, (delta c N)^2 ∂P := by
  let _ := hp.1
  have hi : Integrable (fun N => delta c N ^ 2) P := by
    simp_rw [sq]
    exact (delta_int c).bdd_mul (delta_meas c).aestronglyMeasurable (ae_of_all _ (delta_bound c))
  have hh : 0 ≤ᵐ[P] (fun N => delta c N ^ 2) := ae_of_all _ fun _ => sq_nonneg _
  refine lt_of_le_of_ne (integral_nonneg_of_ae hh) ?_
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg_ae hh hi).mp hz.symm
  have hs : P.map (shift 1) = P := Binary.reference_stationary hp _
  have hu := ae_of_ae_map (f:=shift 1) (μ:=P)
    (show Measurable (shift 1) from (translateIndices 1).measurable).aemeasurable
    (p:=fun N => delta c N ^ 2 = 0) (by rw [hs];exact he)
  obtain ⟨D,s,t,_,hD,hst,hval⟩ := separating_event ha hp hc hn
  have hd : P D = 0 := by
    apply measure_mono_null _ (ae_iff.mp hu)
    intro N hN
    have hm : shift (-1) (shift 1 N) = N := by funext i; simp [shift]
    change ¬delta c (shift 1 N)^2 = 0
    rw [delta,hm,(hval _ hN).1,(hval _ hN).2]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hst)
  simp [Measure.real,hd] at hD
end Mimics.Coupling.Derivative

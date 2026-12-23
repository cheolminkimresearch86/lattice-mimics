module

public import Mimics.CommonMeasure

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Mimics.Averaging
open Endpoint
set_option maxHeartbeats 1200000
variable {a : ℝ} {P : Measure Counts} {f : Counts → ℝ}

structure UnitTest (f : Counts → ℝ) : Prop where
  cont : Continuous f
  lo : 0 ≤ f
  hi : f ≤ 1

theorem UnitTest.int (h : UnitTest f) (μ : Measure Counts) [IsFiniteMeasure μ] :
    Integrable f μ := bounded_int h.cont h.lo h.hi μ

theorem UnitTest.rot (h : UnitTest f) (j : ℤ) : UnitTest (fun x => f (shift j x)) :=
  ⟨h.cont.comp (continuous_pi fun _ => continuous_apply _),fun x => h.lo (shift j x), fun x => h.hi (shift j x)⟩

theorem UnitTest.sq (h : UnitTest f) : UnitTest (fun x => f x ^ 2) :=
  ⟨h.cont.pow 2,fun _ => sq_nonneg _, fun x =>
    (sq_le (h.lo x) (h.hi x)).trans (h.hi x)⟩

theorem UnitTest.mul {g : Counts → ℝ} (h : UnitTest f) (k : UnitTest g) :
    UnitTest (fun x => f x*g x) :=
  ⟨h.cont.mul k.cont,fun x => mul_nonneg (h.lo x) (k.lo x),
    fun x => (mul_le_of_le_one_right (h.lo x) (k.hi x)).trans (h.hi x)⟩

theorem UnitTest.mean (h : UnitTest f) (μ : Measure Counts) [IsProbabilityMeasure μ] :
    (∫ x, f x ∂μ) ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg h.lo,by simpa using integral_mono (h.int μ) (integrable_const (1:ℝ)) h.hi⟩

theorem UnitTest.variance (h : UnitTest f) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    UnitTest (fun x => (f x-p)^2) := by
  refine ⟨(h.cont.sub continuous_const).pow 2,fun _ => sq_nonneg _, fun x => ?_⟩
  change (f x-p)^2 ≤ (1:ℝ)
  have hu : f x ≤ 1 := h.hi x
  have hd : 0 ≤ f x := h.lo x
  nlinarith [hp.1,hp.2]

theorem rotate_int (hp : Sampled a P) (k : ℤ) (g : Counts → ℝ) :
    (∫ x, g (shift k x) ∂P) = ∫ x, g x ∂P := by
  have he : P.map (translateIndices k) = P := Binary.reference_stationary hp _
  conv_rhs => rw [←he,integral_map_equiv]
  rfl

/-- A second layer-cake argument upgrades the event input to a continuous
observable in both slots. Only the reference law is mixed. -/
theorem correlation (ha : 0 < a) (hp : Sampled a P) (h : UnitTest f) :
    Tendsto (fun n : ℕ => ∫ x, f x * f (shift n x) ∂P) atTop
      (𝓝 ((∫ x, f x ∂P)^2)) := by
  let _ := hp.1
  let g := fun x => ENNReal.ofReal (f x)
  let ν := P.withDensity g
  have he (s : Set Counts) (hs : MeasurableSet s) : ν.real s = ∫ x in s, f x ∂P := by
    rw [measureReal_def,show ν = P.withDensity g from rfl, withDensity_apply _ hs]
    unfold g
    rw [←ofReal_integral_eq_lintegral_ofReal (h.int P).integrableOn
       (ae_of_all _ h.lo), ENNReal.toReal_ofReal (integral_nonneg h.lo)]
  have hle : ν ≤ P := by
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [show ν = P.withDensity g from rfl,withDensity_apply _ hs]
    apply le_trans (b:=∫⁻ _ in s, (1:ℝ≥0∞) ∂P)
    · exact lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (show f x ≤ 1 from h.hi x)).trans_eq
        ENNReal.ofReal_one
    simp
  let _ : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (hle univ) (measure_lt_top P _)⟩
  let E := fun t : ℝ => {x | t ≤ f x}
  have hs (t) : MeasurableSet (E t) := measurableSet_le measurable_const h.cont.measurable
  have hr (n : ℕ) : (∫ x, f x * f (shift n x) ∂P) =
      ∫ t in Ioc (0:ℝ) 1, ν.real (shift n ⁻¹' E t) := by
    have ht : (∫ x, f (shift n x) ∂ν) = ∫ x, f x * f (shift n x) ∂P := by
      rw [show ν = P.withDensity g from rfl,integral_withDensity_eq_integral_toReal_smul
        h.cont.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (h.lo _),smul_eq_mul]
    rw [← ht]
    exact ((h.rot n).int ν).integral_eq_integral_Ioc_meas_le
      (ae_of_all _ (h.rot n).lo) (ae_of_all _ (h.rot n).hi)
  have hl : (∫ x, f x ∂P)^2 = ∫ t in Ioc (0:ℝ) 1, (∫ x, f x ∂P)*P.real (E t) := by
    rw [integral_const_mul,pow_two]
    exact congrArg (fun z => (∫ x, f x ∂P)*z)
      ((h.int P).integral_eq_integral_Ioc_meas_le (ae_of_all _ h.lo) (ae_of_all _ h.hi))
  simp_rw [hr,hl]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro n
    have hm : Antitone (fun t => ν.real (shift n ⁻¹' E t)) := by
      intro u v huv
      exact measureReal_mono fun x hx => huv.trans hx
    exact hm.measurable.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro t
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (ENNReal.toReal_mono (measure_ne_top P _) (hle _)).trans measureReal_le_one
  · apply Eventually.of_forall
    intro t
    simp_rw [he _ ((hs t).preimage (show Measurable (shift _) from (translateIndices _).measurable))]
    exact reference_mixing ha hp f h.cont.measurable (fun x => ⟨h.lo x,h.hi x⟩) (E t) (hs t)

end Mimics.Averaging

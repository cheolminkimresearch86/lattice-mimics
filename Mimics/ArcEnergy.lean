module

public import Mimics.BinaryShift
public import Work2.W8RobustDensity
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
/-! Strictness of the finite Fourier Gram bound in Paper I §2.2.
Reuse the W17 square identity and cardinal values. Analytic continuation
on the real line replaces a choice of interpolation nodes. -/
noncomputable section
open Set Filter Topology MeasureTheory Work2 Work2.W8 Matrix
namespace Mimics.Arc

variable {ι : Type*} [Fintype ι]

theorem field_analytic (x c : ι → ℝ) :
    AnalyticOnNhd ℝ (field Finset.univ x c) univ := by
  intro t _
  unfold field
  apply Finset.analyticAt_fun_sum
  intro i _
  apply AnalyticAt.fun_mul analyticAt_const
  let g (u : ℝ) := (((2 * Real.pi * u * x i : ℝ) : ℂ) * Complex.I)
  have hg : AnalyticAt ℝ g t := by
    apply AnalyticAt.fun_mul _ analyticAt_const
    exact (Complex.ofRealCLM.analyticAt _).comp
      ((analyticAt_const.fun_mul analyticAt_id).fun_mul analyticAt_const)
  have h : AnalyticAt ℝ Complex.exp (g t) := analyticAt_cexp.restrictScalars
  exact h.comp hg

def energy (x c : ι → ℝ) : ℝ :=
  ∫ t in Icc (-(1/2 : ℝ)) (1/2), ‖field Finset.univ x c t‖ ^ 2

theorem energy_formula (x c : ι → ℝ) :
    energy x c = ∑ i, ∑ j, c i * c j * sineKernel (x j - x i) := by
  let b := Cutoffs.box (1/2)
  have hw (u : ℝ) : inverseWeight b u = (sineKernel u : ℂ) := by
    rw [← Cutoffs.inverse_halfbox]
    simp only [inverseWeight, Cutoffs.inverse, b, mul_comm]
  have h := finite_square Finset.univ x c (Cutoffs.box_integrable (1/2))
  change ((∫ t, b t * ‖field Finset.univ x c t‖ ^ 2 : ℝ) : ℂ) =
    ∑ i, ∑ j, (c i : ℂ) * c j * inverseWeight b (x j - x i) at h
  simp only [hw] at h
  have he : energy x c = ∫ t, b t * ‖field Finset.univ x c t‖ ^ 2 := by
    rw [energy, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Icc (-(1/2 : ℝ)) (1/2) <;> simp only [b, Cutoffs.box, Set.indicator, ht, ite_true, ite_false, Pi.one_apply, one_mul, zero_mul]
  rw [he]
  exact_mod_cast h

theorem vanish (x c : ι → ℝ) (h : ¬ 0 < energy x c) :
    field Finset.univ x c = 0 := by
  have ha := field_analytic x c
  have hc : Continuous (fun t => ‖field Finset.univ x c t‖ ^ 2) :=
    (continuous_iff_continuousAt.mpr fun t =>
      (ha t (mem_univ _)).continuousAt).norm.pow 2
  apply ha.eq_of_eventuallyEq (g := (0 : ℝ → ℂ)) (fun _ _ => analyticAt_const) (z₀ := 0)
  filter_upwards [Ioo_mem_nhds (show -(1/2 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1/2 by norm_num)] with t ht
  by_contra hne
  apply h
  let f := fun t => ‖field Finset.univ x c t‖ ^ 2
  have hs : IsOpen (Function.support f ∩ Ioo (-(1/2 : ℝ)) (1/2)) :=
    hc.isOpen_support.inter isOpen_Ioo
  have hm : t ∈ Function.support f := pow_ne_zero _ (norm_ne_zero_iff.mpr hne)
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun u => sq_nonneg ‖field Finset.univ x c u‖))
    hc.integrableOn_Icc).mpr <|
      (hs.measure_pos volume ⟨t,hm,ht⟩).trans_le (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))

theorem integer_energy (s : ι → ℤ) (hs : Function.Injective s) (c : ι → ℝ) :
    energy (fun i => s i) c = ∑ i, c i ^ 2 := by
  classical
  rw [energy_formula]
  simp [← Int.cast_sub, sineKernel_int, sub_eq_zero, hs.eq_iff, sq]

theorem strict_energy {a : ℝ} (ha : 0 < a) (s : ι → ℤ) (hs : Function.Injective s)
    (c : ι → ℝ) (hne : c ≠ 0) : 0 < energy (fun i => a * s i) c := by
  by_contra h
  have hz := vanish _ _ h
  have h0 : field Finset.univ (fun i => (s i : ℝ)) c = 0 := by
    funext t
    have he := congrFun hz (t / a)
    have he' (i : ι) : modulation (t / a) (a * s i) = modulation t (s i) := by
      unfold modulation
      rw [show 2 * Real.pi * (t/a) * (a * s i) = 2 * Real.pi * t * s i by field_simp]
    simpa only [field, he', Pi.zero_apply] using he
  have he := integer_energy s hs c
  rw [energy, h0] at he
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, integral_zero] at he
  apply hne
  funext i
  have ht := Finset.single_le_sum (f := fun i => c i ^ 2) (fun j _ => sq_nonneg (c j))
    (Finset.mem_univ i)
  rw [← he] at ht
  exact sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _))

end Mimics.Arc

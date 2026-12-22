module

public import Mathlib.Algebra.Order.Interval.Set.Group

public import Work2.Occurrences
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section

/-! Joint integration against a random locally finite counting measure.
A deterministic unit-cell partition and a measurable cap on the cell mass
supply finite kernels without a uniform bound on configuration counts. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Work2.Model.Config

variable {Ω : Type*} [MeasurableSpace Ω]

private def capped (X : Ω → Config) (hX : Measurable X) (j : ℤ) (n : ℕ) : Kernel Ω ℝ where
  toFun ω := if (X ω).countingMeasure (Ico (j : ℝ) (j+1)) ≤ n then
    (X ω).countingMeasure.restrict (Ico (j : ℝ) (j+1)) else 0
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hm := measurable_countingMeasure.comp hX
    have hcell : Measurable (fun ω => (X ω).countingMeasure (Ico (j : ℝ) (j+1))) :=
      (Measure.measurable_coe measurableSet_Ico).comp hm
    have hr : Measurable (fun ω => (X ω).countingMeasure (s ∩ Ico (j : ℝ) (j+1))) :=
      (Measure.measurable_coe (hs.inter measurableSet_Ico)).comp hm
    convert hr.ite (measurableSet_le hcell (measurable_const (a := (n : ℝ≥0∞)))) (measurable_const (a := (0 : ℝ≥0∞))) using 1
    funext ω
    split_ifs <;> simp [Measure.restrict_apply hs, *]
    exact Classical.decPred _

private instance (X : Ω → Config) (hX : Measurable X) (j : ℤ) (n : ℕ) :
    IsFiniteKernel (capped X hX j n) where
  exists_univ_le := by
    refine ⟨n, by simp, ?_⟩
    intro ω
    change (if _ then _ else (0 : Measure ℝ)) univ ≤ _
    split_ifs with h <;> simp [*]

theorem measurable_random_lintegral (X : Ω → Config) (hX : Measurable X)
    {f : Ω × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun ω => ∫⁻ x, f (ω,x) ∂(X ω).countingMeasure) := by
  have hcell (j : ℤ) : Measurable (fun ω =>
      ∫⁻ x in Ico (j : ℝ) (j+1), f (ω,x) ∂(X ω).countingMeasure) := by
    have hm : Measurable (fun ω => ⨆ n : ℕ, ∫⁻ x, f (ω,x) ∂capped X hX j n ω) :=
      Measurable.iSup (fun n => hf.lintegral_kernel_prod_right' (κ := capped X hX j n))
    convert hm using 1
    funext ω
    apply le_antisymm
    · have he : (X ω).countingMeasure (Ico (j : ℝ) (j+1)) ≠ ∞ :=
        ne_top_of_le_ne_top (isCompact_Icc.measure_lt_top (μ := (X ω).countingMeasure)).ne
          (measure_mono Ico_subset_Icc_self)
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt he
      apply le_iSup_of_le n
      change _ ≤ ∫⁻ x, _ ∂(if _ then _ else (0 : Measure ℝ))
      simp [hn.le]
    · apply iSup_le
      intro n
      change (∫⁻ x, _ ∂(if _ then _ else (0 : Measure ℝ))) ≤ _
      split_ifs <;> simp
  convert Measurable.tsum (L := .unconditional ℤ) hcell using 1
  funext ω
  simpa only [iUnion_Ico_intCast, Measure.restrict_univ] using
    (lintegral_iUnion (μ := (X ω).countingMeasure) (fun _ => measurableSet_Ico)
      (pairwise_disjoint_Ico_intCast ℝ) (fun x => f (ω,x)))

theorem measurable_rawPairs {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (fun C : Config => C.rawPairs s) := by
  classical
  simp_rw [rawPairs_eq_integral]
  let g (x y : ℝ) := (Ico (0 : ℝ) 1).indicator
    (fun u => s.indicator (fun _ => (1 : ℝ≥0∞)) (y-u)) x
  apply measurable_random_lintegral (X := id) measurable_id
    (f := fun z : Config × ℝ => ∫⁻ y, g z.2 y ∂z.1.countingMeasure)
  apply measurable_random_lintegral (X := fun z : Config × ℝ => z.1) measurable_fst
    (f := fun z : (Config × ℝ) × ℝ => g z.1.2 z.2)
  have h : Measurable (fun z : (Config × ℝ) × ℝ =>
      (if z.1.2 ∈ Ico (0 : ℝ) 1 ∧ z.2 - z.1.2 ∈ s then (1 : ℝ≥0∞) else 0)) :=
    measurable_const.ite ((measurable_fst.snd measurableSet_Ico).inter
      ((measurable_snd.sub measurable_fst.snd) hs)) measurable_const
  convert h using 1
  funext z
  by_cases hx : z.1.2 ∈ Ico (0 : ℝ) 1 <;>
    by_cases hg : z.2 - z.1.2 ∈ s <;> simp_all [Set.indicator, g]

end Work2.Model.Config

#print axioms Work2.Model.Config.measurable_random_lintegral
#print axioms Work2.Model.Config.measurable_rawPairs

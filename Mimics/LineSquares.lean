module

public import Mimics.OffsetAverage

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate


def strip (i : ℤ) := Set.Ico (-(i:ℝ)) (-(i:ℝ)+1)

theorem strips_cover : (⋃ i, strip i) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine Set.mem_iUnion.mpr ⟨-⌊x⌋,?_⟩
  rw [strip,Int.cast_neg,neg_neg]
  exact ⟨Int.floor_le x,Int.lt_floor_add_one x⟩

theorem strip_sum (f : ℝ → ℝ) (i : ℤ) :
    (∫ x in strip i, f x) = ∫ x in Set.Ico (0:ℝ) 1, f (x + -(i:ℝ)) := by
  rw [← integral_indicator (s := strip i) measurableSet_Ico,
      ← integral_indicator (s := Set.Ico (0:ℝ) 1) measurableSet_Ico,
      ← integral_add_right_eq_self ((strip i).indicator f) (-(i:ℝ))]
  apply integral_congr_ae
  filter_upwards with x
  have he : x + -(i:ℝ) ∈ strip i ↔ x ∈ Set.Ico (0:ℝ) 1 := by
    simp only [strip,Set.mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith
  simp only [Set.indicator,he]

theorem samples_regular {f : ℝ → ℝ} (hc : Continuous f) {C : ℝ}
    (h : ∀ x (I : Finset ℤ), ∑ i ∈ I, (f (x + -(i:ℝ)))^2 ≤ C) : Regular f := by
  have hi (x y : ℝ) : IntegrableOn (fun t => f t^2) (Set.Ico x y) :=
    ((hc.pow 2).continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
      Set.Ico_subset_Icc_self
  refine ⟨hc,?_, C+1,fun x => ?_⟩
  · rw [← integrableOn_univ,← strips_cover]
    apply integrableOn_iUnion_of_summable_integral_norm (fun i => hi _ _)
    refine summable_of_sum_le (c := C) (fun i => integral_nonneg fun _ => norm_nonneg _) ?_
    intro I
    change ∑ i ∈ I, (∫ x in strip i, ‖f x ^2‖) ≤ C
    simp_rw [strip_sum (fun x => ‖f x ^2‖),Real.norm_of_nonneg (sq_nonneg _)]
    have hj (i : ℤ) : IntegrableOn (fun x => f (x + -(i:ℝ))^2) (Set.Ico (0:ℝ) 1) := by
      have hh : Continuous (fun x : ℝ => f (x + -(i:ℝ))^2) := by fun_prop
      exact (hh.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self
    rw [← integral_finsetSum I (fun i _ => hj i)]
    have hs := integral_mono (integrable_finsetSum I (fun i _ => hj i)) (integrable_const C)
      (fun x => h x I)
    simpa [integral_const,Measure.real,Real.volume_Ico] using hs
  · have hh : f x ^ 2 ≤ C := by simpa using h x {0}
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (f x),sq_nonneg (|f x|-1)]

end Mimics.Alignment

module

public import Mimics.KRepresentation

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

open Alignment Tail
variable {r : ℕ} {X : Measure Config}

theorem weight_joint (c : ℝ) : Measurable (fun p : Config × ℝ => weightSum (move (p.2*c) p.1)) := by
  apply Measurable.tsum
  intro j
  apply measurable_const.mul
  let f (q : (Config × ℝ) × Config.Mark) := (Tail.cell j).indicator (fun _ => (1:ℝ≥0∞)) (q.2.1+q.1.2*c)
  have hm : Measurable f := (measurable_const.indicator (show MeasurableSet (Tail.cell j)
    from measurableSet_Icc)).comp (by fun_prop : Measurable (fun q : (Config × ℝ) × Config.Mark =>
      q.2.1+q.1.2*c))
  have he (p : Config × ℝ) :
      (move (p.2*c) p.1).count (Tail.cell j) = ∑' l : p.1.Label, f (p,Config.mark p.1 l) := by
    change (p.1.translate _).count _ = _
    rw [Config.count_translate,Config.count_eq_labelSum]
    apply tsum_congr
    intro l
    change ((fun x => x + p.2*c) ⁻¹' (Tail.cell j)).indicator _ l.1 = (Tail.cell j).indicator (fun _ => (1:ℝ≥0∞)) (l.1+p.2*c)
    by_cases h : l.1 + p.2*c ∈ Tail.cell j
    · rw [Set.indicator_of_mem (show l.1 ∈ (fun x => x + p.2*c) ⁻¹' Tail.cell j from h),Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (show l.1 ∉ (fun x => x + p.2*c) ⁻¹' Tail.cell j from h),Set.indicator_of_notMem h]
  simp_rw [he]
  exact Config.measurable_label_sum Prod.fst measurable_fst hm

theorem countable_labels (C : Config) : Countable C.Label := by
  rw [←Set.countable_univ_iff]
  refine (Set.countable_iUnion (fun n : ℕ => (labelsIn C (-(n:ℝ)) n).finite_toSet.countable)).mono ?_
  intro l _
  obtain ⟨n,hn⟩ := exists_nat_gt |l.1|
  exact Set.mem_iUnion.mpr ⟨n,(labelsIn_mem _ _ _ _).mpr (abs_le.mp hn.le)⟩

theorem difference_mass (F : Test r) (t c : ℝ) (hc : c ≠ 0) (C : Config) :
    ‖C.factorialSum (average c (translated F (fun _ => t) - F))‖ₑ ≤
    ∫⁻ u : ℝ, ‖kernel (u-t/c)-kernel u‖ₑ *
      (ENNReal.ofReal (decayCost F) * weightSum (move (u*c) C)^r) := by
  have := countable_labels C
  have : Countable (Fin r ↪ C.Label) := Function.Injective.countable
    (show Function.Injective (fun l : Fin r ↪ C.Label => ⇑l) from DFunLike.coe_injective)
  let w (u : ℝ) := kernel (u-t/c)-kernel u
  let f (l : Fin r ↪ C.Label) (u : ℝ) := w u * F (fun i => (l i).1+u*c)
  have hf (l : Fin r ↪ C.Label) : Continuous (f l) := by unfold f w; fun_prop
  have he : C.factorialSum (average c (translated F (fun _ => t) - F)) =
      ∑' l : Fin r ↪ C.Label, ∫ u, f l u := by
    exact tsum_congr fun l => difference_formula F t c hc _
  rw [he]
  refine eNorm_tsum_le_tsum_eNorm.trans ((tsum_le_tsum
    (fun l => eNorm_integral_le_lintegral_eNorm (f l))).trans ?_)
  rw [←lintegral_tsum (f:=fun l u => ‖f l u‖ₑ) (fun l => (hf l).measurable.eNorm.aemeasurable)]
  apply lintegral_mono
  intro u
  simp only [f,eNorm_mul,ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  have hx := absoluteMass_bound (F:=F) (decayCost_nn F) (fun x => (radial_bound F x).trans
    (mul_le_mul_of_nonneg_left (radial_product x) (decayCost_nn _))) (move (u*c) C)
  unfold absoluteMass at hx
  rw [← ((Equiv.refl (Fin r)).embeddingCongr (moveLabels (u*c) C)).tsum_eq] at hx
  exact hx

theorem mean_bound (h : KLaw X) (hr : 0 < r) (F : Test r) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (t c : ℝ), c ≠ 0 →
      ‖mean X (translated F (fun _ => t)) - mean X F‖ₑ ≤
        (∫⁻ u : ℝ, ‖kernel (u-t/c)-kernel u‖ₑ) * K := by
  let _ := h.1
  obtain ⟨_,g,_⟩ := envelope_exists (narrow_pos hr) 1
  let M := ENNReal.ofReal weightMass ^ r * ENNReal.ofReal (momentCap g r)
  let D := ENNReal.ofReal (decayCost F)
  refine ⟨D*M,by unfold D M; finiteness,fun t c hc => ?_⟩
  let w (u : ℝ) := ‖kernel (u-t/c)-kernel u‖ₑ
  have hw : Measurable w := by unfold w; fun_prop
  rw [mean_difference h hr F t c,mean]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    ((lintegral_mono (difference_mass F t c hc)).trans ?_)
  let G (C : Config) (u : ℝ) := w u * (D * weightSum (move (u*c) C)^r)
  have hg : Measurable (Function.uncurry G) := (hw.comp measurable_snd).mul
    (measurable_const.mul ((weight_joint c).pow_const r))
  rw [lintegral_lintegral_swap hg.aemeasurable,←lintegral_mul_const (D*M) hw]
  apply lintegral_mono
  intro u
  have hu : Measurable (fun C => weightSum (move (u*c) C)^r) :=
    (measurable_weightSum.comp (move _).measurable).pow_const _
  change (∫⁻ C, w u * (D * weightSum (move (u*c) C)^r) ∂X) ≤ w u * (D*M)
  have hmu : Measurable (fun C => D * weightSum (move (u*c) C)^r) := measurable_const.mul hu
  rw [lintegral_const_mul (w u) hmu,lintegral_const_mul D hu]
  exact mul_le_mul_right (mul_le_mul_right (moved_moment hr (narrow h hr) g (u*c)) _) _

end Mimics.HalfTest

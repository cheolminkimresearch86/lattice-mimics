module

public import Mimics.TiltLaw

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open Set
variable {a : ℝ} {P : Measure Counts} {c : Coeff} {D : Set Counts}

theorem slice_cont (P : Measure Counts) [IsProbabilityMeasure P] (c : Coeff) (D : Set Counts) :
    ContinuousOn (slice c P D) (Ico (0:ℝ) 1) := by
  have ht : ContinuousOn (fun θ => ∫ N in D, score c θ N ∂P) (Ico (0:ℝ) 1) := by
    refine continuousOn_of_dominated (F:=score c) (fun θ _ => (score_section c θ).aestronglyMeasurable)
      ?_ (integrable_const (ceiling c)) (ae_of_all _ (score_cont c))
    intro θ hθ
    exact ae_of_all _ fun N => (Real.norm_eq_abs _).le.trans (score_bound c hθ N)
  exact (continuousOn_const (c:=P.real D) |>.add (ht.const_mul (epsilon c))).congr
    (fun _ h => slice_eq c P D h)

theorem right_compare {f g : ℝ → ℝ} (hf : ContinuousOn f (Ico (0:ℝ) 1))
    (hg : ContinuousOn g (Ico (0:ℝ) 1)) (he : f 0 < g 0) :
    ∃ v ∈ Ioo (0:ℝ) 1, (∫ x in Ico 0 v, f x ∂uniform) < ∫ x in Ico 0 v, g x ∂uniform := by
  have hz : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  have hn : ∀ᶠ x in 𝓝[Ico (0:ℝ) 1] 0, f x < g x := (hf 0 hz).eventually_lt (hg 0 hz) he
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp hn
  let v := min (δ/2) (1/2)
  have hv : 0 < v := by unfold v; positivity
  have hu : v < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hi : Icc (0:ℝ) v ⊆ Ico 0 1 := fun _ h => ⟨h.1,h.2.trans_lt hu⟩
  have hh : ∀ x ∈ Ioc (0:ℝ) v, f x ≤ g x := by
    intro x hx
    have hm : x ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx.1]
      exact hx.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    exact (show f x < g x from hd ⟨hm,hi (Ioc_subset_Icc_self hx)⟩).le
  refine ⟨v,⟨hv,hu⟩,?_⟩
  rw [uniform,Measure.restrict_restrict measurableSet_Ico,
    inter_eq_left.mpr (Ico_subset_Ico_right hu.le),integral_Ico_eq_integral_Ioc,
    integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le hv.le,
    ←intervalIntegral.integral_of_le hv.le]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hv (hf.mono hi) (hg.mono hi) hh ⟨0,⟨le_rfl,hv.le⟩,he⟩

theorem slice_identified [IsProbabilityMeasure P] {E : Set Counts}
    (hd : MeasurableSet D) (he : MeasurableSet E)
    (hm : ∀ v ∈ Ioo (0:ℝ) 1, tilt c P (Ico 0 v ×ˢ D) = tilt c P (Ico 0 v ×ˢ E)) :
    slice c P D 0 = slice c P E 0 := by
  have h (v) (hv : v ∈ Ioo (0:ℝ) 1) :
      (∫ x in Ico 0 v, slice c P D x ∂uniform) = ∫ x in Ico 0 v, slice c P E x ∂uniform := by
    rw [←rect_real c P measurableSet_Ico hd,←rect_real c P measurableSet_Ico he,Measure.real,hm v hv]
    rfl
  rcases lt_trichotomy (slice c P D 0) (slice c P E 0) with hl|hl|hl
  · obtain ⟨v,hv,h1⟩ := right_compare (slice_cont P c D) (slice_cont P c E) hl
    exact (h1.ne (h v hv)).elim
  · exact hl
  · obtain ⟨v,hv,h1⟩ := right_compare (slice_cont P c E) (slice_cont P c D) hl
    exact (h1.ne (h v hv).symm).elim

end Mimics.Coupling

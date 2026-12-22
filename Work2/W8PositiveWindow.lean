module

public import Work2.W8Positive
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
-- L2 port. Limit tactic imports without changing proof bodies.
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Measurability
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Overlap of the two finite anchor intervals in the ordinary square. -/
noncomputable section
open MeasureTheory Set
namespace Work2.W8

def clipped (a B : ℝ) (f : ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  if z.1 ∈ Ico a (a+B) ∧ z.1+z.2 ∈ Ico a (a+B) then f z.2 else 0

theorem integrable_clipped (a B : ℝ) (μ : Measure ℝ) [SFinite μ]
    {f : ℝ → ℂ} (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (clipped a B f) (volume.prod μ) := by
  let I := Ico a (a+B)
  have hI : Integrable (I.indicator (fun _ => (1:ℝ))) volume :=
    integrable_indicator_iff (measurableSet_Ico (a:=a) (b:=a+B)) |>.mpr (integrable_const _)
  have hm : Measurable (clipped a B f) := (hf.comp measurable_snd).ite
    ((measurableSet_Ico.preimage measurable_fst).inter
      (measurableSet_Ico.preimage (measurable_fst.add measurable_snd))) measurable_const
  apply (hI.mul_prod hi.norm).mono' hm.aestronglyMeasurable
  refine ae_of_all _ (fun z => ?_)
  change ‖clipped a B f z‖ ≤ I.indicator (fun _ => (1:ℝ)) z.1 * ‖f z.2‖
  by_cases hx : z.1 ∈ I
  · by_cases hy : z.1+z.2∈I <;> simp [clipped,← show I = Ico a (a+B) from rfl,hx,hy]
  · simp [clipped,← show I = Ico a (a+B) from rfl,hx]

theorem clipped_slice (a B : ℝ) (f : ℝ → ℂ) (u : ℝ) :
    (∫ x, clipped a B f (x,u)) = (overlap B u:ℂ)*f u := by
  let I := Ico a (a+B) ∩ Ico (a-u) (a+B-u)
  have hm : MeasurableSet I := measurableSet_Ico.inter measurableSet_Ico
  have he (x : ℝ) : clipped a B f (x,u) = I.indicator (fun _ => f u) x := by
    have h : x+u ∈ Ico a (a+B) ↔ x ∈ Ico (a-u) (a+B-u) := by
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    simp [clipped,I,Set.indicator,h]
  simp_rw [he]
  rw [integral_indicator_const _ hm]
  change (volume.real I : ℂ) * f u = _
  congr 2
  rw [show I = Ico (max a (a-u)) (min (a+B) (a+B-u)) by exact Ico_inter_Ico,Real.volume_real_Ico]
  unfold overlap
  simp only [abs_eq_max_neg,max_def,min_def]
  split_ifs <;> linarith

theorem integral_clipped (a B : ℝ) (μ : Measure ℝ) [SFinite μ]
    {f : ℝ → ℂ} (hf : Measurable f) (hi : Integrable f μ) :
    (∫ z, clipped a B f z ∂volume.prod μ) = ∫ u, (overlap B u:ℂ)*f u ∂μ := by
  rw [integral_prod_symm _ (integrable_clipped a B μ hf hi)]
  simp only [clipped_slice]

/-- Difference of two points in an interval of length B has the triangular
overlap density with respect to the unnormalized product volume. -/
theorem interval_difference_integral (a B : ℝ) {f : ℝ → ℂ} (hf : Measurable f) (hi : Integrable f) :
    (∫ p in Ico a (a+B), ∫ q in Ico a (a+B), f (q-p)) = ∫ u, (overlap B u:ℂ)*f u := by
  let I := Ico a (a+B)
  let H (z : ℝ × ℝ) := if z.1∈I ∧ z.2∈I then f (z.2-z.1) else 0
  let e := MeasurableEquiv.shearAddRight ℝ
  have hp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_add volume volume
  have he (z : ℝ × ℝ) : H (e z) = clipped a B f z := by
    change (if z.1∈I ∧ z.1+z.2∈I then f (z.1+z.2-z.1) else 0) = _
    simp only [add_sub_cancel_left]
    rfl
  have hm : Measurable H := (hf.comp (measurable_snd.sub measurable_fst)).ite
    ((measurableSet_Ico.preimage measurable_fst).inter (measurableSet_Ico.preimage measurable_snd)) measurable_const
  have hH : Integrable H (volume.prod volume) := by
    apply (hp.integrable_comp_emb e.measurableEmbedding).mp
    simpa [Function.comp_def,he] using integrable_clipped a B volume hf hi
  calc
    _ = ∫ z, H z ∂volume.prod volume := by
      rw [integral_prod _ hH,←integral_indicator (measurableSet_Ico (a:=a) (b:=a+B))]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x∈I
      · rw [Set.indicator_of_mem hx,←integral_indicator (measurableSet_Ico (a:=a) (b:=a+B))]
        change (∫ y, I.indicator (fun y => f (y-x)) y) = ∫ y, H (x,y)
        simp only [H,hx,true_and,Set.indicator]
      · rw [Set.indicator_of_notMem hx]
        simp only [H,hx,false_and,if_false,integral_zero]
    _ = ∫ z, clipped a B f z ∂volume.prod volume := by
      rw [←hp.integral_comp e.measurableEmbedding]
      simp [he]
    _ = _ := integral_clipped a B volume hf hi

#print axioms integral_clipped
#print axioms interval_difference_integral
end Work2.W8

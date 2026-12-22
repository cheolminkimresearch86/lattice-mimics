module

public import Mimics.StepCost
public import Mimics.ShiftControl

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Config} {r : ℕ} {a B : ℝ}

structure Frame (B : ℝ) (r : ℕ) (P : Measure Ω) (X : Ω → Config) : Prop where
  meas : Measurable X
  band : 0 < B
  order : 0 < r
  one : AtOrder B (P.map X) r
  two : AtOrder B (P.map X) (r+r)

omit [IsProbabilityMeasure P] in
theorem Frame.mp (d : Frame B r P X) : MeasurePreserving X P (P.map X) := ⟨d.meas,rfl⟩

theorem Frame.prob (d : Frame B r P X) : IsProbabilityMeasure (P.map X) :=
  (Measure.isProbabilityMeasure_map_iff d.meas.aemeasurable).mpr inferInstance

theorem Frame.ready (d : Frame B r P X) : ∀ᵐ ω ∂P, Ready (X ω) := by
  let _ := d.prob
  exact ae_of_ae_map d.meas.aemeasurable (ae_all_orders d.band d.order d.one)

theorem Frame.finite (d : Frame B r P X) (t : ℝ) :
    ∀ᵐ ω ∂P, weightSum (move t (X ω)) ≠ ∞ := by
  let _ := d.prob
  exact ae_of_ae_map d.meas.aemeasurable (load_finite d.band d.order d.one t)

theorem Frame.load (d : Frame B r P X) (t : ℝ) :
    Integrable (fun ω => loadAt r t (X ω)) P := by
  let _ := d.prob
  obtain ⟨_,g,_⟩ := envelope_exists d.band 1
  exact ((square_moment d.order d.two g t).1.comp_measurePreserving d.mp).integrable (by norm_num)

theorem Frame.stat_int (d : Frame B r P X) (F : SchwartzMap (Coordinates r) ℂ) (t : ℝ) :
    Integrable (fun ω => stat F t (X ω)) P := by
  let _ := d.prob
  exact ((stat_L2 d.band d.order d.one d.two F t).comp_measurePreserving d.mp).integrable (by norm_num)

omit [IsProbabilityMeasure P] in
theorem Frame.mean (d : Frame B r P X) {F : SchwartzMap (Coordinates r) ℂ}
    (hf : Box B F) (t : ℝ) : (∫ ω, stat F t (X ω) ∂P) = refMean F := by
  unfold stat
  rw [← integral_map d.meas.aemeasurable (d.one _ (translated_box hf (fun _ => t))).2.1.aestronglyMeasurable]
  exact stat_mean d.one hf t

def mask (s : Set Ω) := s.indicator (fun _ => (1:ℂ))

theorem mask_L2 {s : Set Ω} (hs : MeasurableSet s) :
    MemLp (mask s) 2 P ∧ (∫ ω, ‖mask s ω‖^2 ∂P) ≤ 1 := by
  have hm : MemLp (mask s) 2 P := (memLp_const _).indicator hs.nullMeasurableSet
  refine ⟨hm,?_⟩
  have hb (ω) : ‖mask s ω‖^2 ≤ (1:ℝ) := by
    unfold mask Set.indicator
    split <;> simp
  simpa using integral_mono ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
    (integrable_const (1:ℝ)) hb

theorem Frame.mask_sum (d : Frame B r P X) (ha : 0 < a) (g : Envelope B 1)
    {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) (t : ℝ) {s : Set Ω}
    (hs : MeasurableSet s) (I : Finset ℤ) :
    ∑ i ∈ I, ‖∫ ω, mask s ω * centered F (loc a t i) (X ω) ∂P‖^2 ≤ besselCost a g F := by
  have hm := mask_L2 (P := P) hs
  have hh := any_multiplier d.meas ha d.band d.order d.one d.two g hf t hm.1
  exact (hh.1.sum_le_tsum I (fun _ _ => sq_nonneg _)).trans
    (hh.2.trans (mul_le_of_le_one_right (besselCost_nn _ _ _) hm.2))

end Mimics.Alignment

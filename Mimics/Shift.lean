module

public import Mimics.Translations
public import Mimics.GridMatch65

@[expose] public section
/-! Test shifts, physical translations, and the sign of reindexing in Lemma 6.5. -/
noncomputable section
open Work2.Model MeasureTheory Set
open scoped ENNReal
namespace Mimics

def move (t : ℝ) : Config ≃ᵐ Config where
  toFun C := C.translate t
  invFun C := C.translate (-t)
  left_inv C := by
    apply Config.countingMeasure_injective
    ext s hs
    simp only [Config.countingMeasure_apply _ hs, Config.count_translate,
      preimage_preimage, add_neg_cancel_right]
    simp
  right_inv C := by
    apply Config.countingMeasure_injective
    ext s hs
    simp only [Config.countingMeasure_apply _ hs, Config.count_translate,
      preimage_preimage]
    simp
  measurable_toFun := Config.measurable_translate _
  measurable_invFun := Config.measurable_translate _

def moveLabels (t : ℝ) (C : Config) : C.Label ≃ (move t C).Label :=
  Equiv.sigmaCongr (Equiv.addRight t) fun x => finCongr (by
    change C.mult x = C.mult (x+t-t)
    rw [add_sub_cancel_right])

theorem translate_factorial (t : ℝ) (C : Config) {r : ℕ}
    (F : SchwartzMap (Coordinates r) ℂ) :
    (move t C).factorialSum F = C.factorialSum (translated F (fun _ => t)) := by
  symm
  exact ((Equiv.refl (Fin r)).embeddingCongr (moveLabels t C)).tsum_eq
    (fun l => F (fun i => (l i).1))

theorem order_move {B : ℝ} {r : ℕ} {X : Measure Config} (h : AtOrder B X r) (t : ℝ) :
    AtOrder B (X.map (move t)) r := by
  intro F hf
  obtain ⟨hs,hi,he⟩ := h _ (translated_box hf (fun _ => t))
  refine ⟨(move t).measurableEmbedding.ae_map_iff.mpr ?_,
    (move t).measurableEmbedding.integrable_map_iff.mpr ?_, ?_⟩
  · filter_upwards [hs] with C hC
    exact ((Equiv.refl (Fin r)).embeddingCongr (moveLabels t C)).summable_iff.mp hC
  · simpa only [Function.comp_def, translate_factorial] using hi
  · rw [integral_map_equiv]
    simp_rw [translate_factorial]
    exact he.trans (reference_translate F t)

theorem mimic_move {B : ℝ} {X : Measure Config} (h : Mimic B X) (t : ℝ) :
    Mimic B (X.map (move t)) :=
  ⟨by let _ := h.1; exact (Measure.isProbabilityMeasure_map_iff (move t).measurable.aemeasurable).mpr h.1,
    fun r hr => order_move (h.2 r hr) t⟩

variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts}

theorem grid_shift (ha : 0 < a) (θ : ℝ) (k : ℤ) (N : Counts) :
    grid ha θ (shift k N) = move (-a*k) (grid ha θ N) := by
  apply Config.countingMeasure_injective
  ext s hs
  change (grid ha θ (shift k N)).countingMeasure s =
    ((grid ha θ N).translate (-a*k)).countingMeasure s
  rw [Config.countingMeasure_apply _ hs, Config.countingMeasure_apply _ hs,
    Config.count_translate, grid_count, grid_count]
  rw [← (Equiv.addRight k).tsum_eq (fun j =>
    ((fun x : ℝ => x + -a*k) ⁻¹' s).indicator (fun _ => (N j : ℝ≥0∞)) (site a θ j))]
  apply tsum_congr
  intro j
  have hz : site a θ (j+k) + -a*k = site a θ j := by
    unfold site; push_cast; ring
  have hh : site a θ (j+k) ∈ ((fun x : ℝ => x + -a*k) ⁻¹' s) ↔ site a θ j ∈ s := by
    change site a θ (j+k) + -a*k ∈ s ↔ _
    rw [hz]
  by_cases hj : site a θ j ∈ s
  · exact (Set.indicator_of_mem hj _).trans (Set.indicator_of_mem (hh.mpr hj) (fun _ => (N (j+k) : ℝ≥0∞))).symm
  · exact (Set.indicator_of_notMem hj _).trans (Set.indicator_of_notMem (hh.not.mpr hj) (fun _ => (N (j+k) : ℝ≥0∞))).symm

theorem fixed_shift {ha : 0 < a} (h : FixedClass ha B Q) (k : ℤ) :
    FixedClass ha B (Q.map (shift k)) := by
  have hm : Measurable (shift k) := (translateIndices k).measurable
  have hg : Measurable (grid ha 0) :=
    (grid_measurable ha).comp (measurable_const.prodMk measurable_id)
  have he : fixed ha 0 (Q.map (shift k)) = (fixed ha 0 Q).map (move (-a*k)) := by
    rw [fixed, fixed, Measure.map_map hg hm, Measure.map_map (move _).measurable hg]
    exact congrArg (fun f => Q.map f) (funext (grid_shift ha 0 k))
  let _ := h.1
  exact ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr h.1, he.symm ▸ mimic_move h.2 (-a*k)⟩

theorem common_fixed (hp : FixedClass ha B P)
    (hm : MixingInput P (fun n : ℕ => translateIndices (n : ℤ)))
    (hμ : ∃ μ : Measure Counts, 0 < μ.real univ ∧ ∀ R, FixedClass ha B R → μ ≤ R)
    (hq : FixedClass ha B Q) : Q = P :=
  grid_claim65 ha B P hp hm (fun _ h => fixed_shift h) hμ Q hq

end Mimics

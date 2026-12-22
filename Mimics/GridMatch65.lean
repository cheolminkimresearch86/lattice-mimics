module

public import Mimics.GridSpec65
public import Mimics.Match65

@[expose] public section
/-! The proof uses the Paper I open coordinate box, including ordinary
expectations, and the genuine grid map. It does not use Work2.Matches. -/
noncomputable section
open MeasureTheory Set Work2.Model
open scoped ENNReal
namespace Mimics
variable {a B c : ℝ}

theorem residual_mimic {X Y Z : Measure Config} (hx : Mimic B X) (hy : Mimic B Y)
    (hz : IsProbabilityMeasure Z) (h0 : 0 < c) (h1 : c < 1)
    (he : Y = ENNReal.ofReal c • X + ENNReal.ofReal (1-c) • Z) : Mimic B Z := by
  have hb : 0 < 1-c := sub_pos.mpr h1
  have hle : ENNReal.ofReal (1-c) • Z ≤ Y := by rw [he]; exact Measure.le_add_left le_rfl
  have hd : Z ≤ ENNReal.ofReal (1-c)⁻¹ • Y := by
    apply Measure.le_iff.mpr
    intro s _
    have h := hle s
    rw [smul_apply, smul_eq_mul] at h ⊢
    calc
      Z s = ENNReal.ofReal (1-c)⁻¹ * (ENNReal.ofReal (1-c) * Z s) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le), inv_mul_cancel₀ hb.ne',
          ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_right h _
  refine ⟨hz, ?_⟩
  intro r hr F hf
  obtain ⟨hsy,hiy,hey⟩ := hy.2 r hr F hf
  obtain ⟨_,hix,hex⟩ := hx.2 r hr F hf
  have hiz := Integrable.of_measure_le_smul ENNReal.ofReal_ne_top hd hiy
  refine ⟨(Measure.absolutelyContinuous_of_le_smul hd).ae_le hsy,hiz,?_⟩
  rw [he, integral_add_measure (hix.smul_measure ENNReal.ofReal_ne_top)
    (hiz.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal h0.le, ENNReal.toReal_ofReal hb.le, hex] at hey
  apply smul_right_injective ℂ hb.ne'
  exact (eq_sub_of_add_eq' hey).trans (by dsimp only; rw [sub_smul, one_smul])

theorem fixed_removable {ha : 0 < a} {P : Measure Counts} (hp : FixedClass ha B P) :
    Removable P (FixedClass ha B) := by
  intro Q hq c h0 h1 hle
  have hP : Solution P ∅ P := ⟨hp.1, by simp⟩
  have hQ : Solution P ∅ Q := ⟨hq.1, by simp⟩
  obtain ⟨R,hr,he⟩ := peel hP hQ h0 h1 hle
  have hm : Measurable (grid ha 0) :=
    (grid_measurable ha).comp (measurable_const.prodMk measurable_id)
  have : IsProbabilityMeasure R := hr.1
  have hR : IsProbabilityMeasure (fixed ha 0 R) := by
    constructor
    unfold fixed
    rw [Measure.map_apply hm MeasurableSet.univ]
    simp
  refine ⟨R, ⟨hr.1, residual_mimic hp.2 hq.2 hR h0 h1 ?_⟩, he⟩
  unfold fixed
  rw [he, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable]

theorem grid_claim65 (ha : 0 < a) (B : ℝ) (P : Measure Counts) : GridClaim65 ha B P := by
  rintro hp hm hs ⟨μ,hμ,hc⟩ Q hq
  have : IsProbabilityMeasure P := hp.1
  let e := fun n : ℕ => translateIndices (n : ℤ)
  exact common_class (fun _ hr => hr.1) (fixed_removable hp) hp
    (fun n => e n) (fun n => (e n).symm)
    (fun n => (e n).measurable) (fun n => (e n).symm.measurable)
    (fun n x => (e n).apply_symm_apply x)
    (fun R hr n => hs R hr (-(n:ℤ)))
    (fun _ hν s h => mix_submeasure hm hν s h) μ hμ hc hq

end Mimics

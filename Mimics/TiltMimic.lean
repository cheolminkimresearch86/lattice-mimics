module

public import Mimics.TiltLaw

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

variable {r : ℕ} {a B : ℝ} {P : Measure Counts} {c : Coeff}
  (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ)

theorem tilt_expectation (hu : a < 1) (hw : a*(1+B) ≤ 1) (hp : Sampled a P)
    (hr : 0 < r) (hf : Box B F) (hi : Integrable (rawTest ha F) (uniform.prod P)) (c : Coeff) :
    Integrable (rawTest ha F) (tilt c P) ∧
    (∫ p, rawTest ha F p ∂tilt c P) = ∫ p, rawTest ha F p ∂uniform.prod P := by
  let _ := hp.1
  let _ := Alignment.uniform_phase.1
  let W (p : Joint) := ENNReal.ofReal (density c p)
  have hm : Measurable W := (density_meas c).ennreal_ofReal
  have ht : ∀ᵐ p ∂uniform.prod P, W p < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun p => (W p).toReal • rawTest ha F p) =ᵐ[uniform.prod P]
      fun p => rawTest ha F p + (epsilon c:ℂ) * ((jointScore c p:ℂ) * rawTest ha F p) := by
    filter_upwards [density_ae c P] with p h
    rw [show (W p).toReal = density c p from ENNReal.toReal_ofReal h.le,
      Complex.real_smul,density,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one]
    ring
  have hi' := (score_test_int ha F c hi).const_mul (epsilon c:ℂ)
  change Integrable _ ((uniform.prod P).withDensity W) ∧
    (∫ p, rawTest ha F p ∂(uniform.prod P).withDensity W) = _
  rw [integrable_withDensity_iff_integrable_smul' hm ht,integral_withDensity_eq_integral_toReal_smul hm ht,
    integral_congr_ae he,integral_add hi hi',integral_const_mul,all_orders ha F c hu hw hp hr hf hi,
    mul_zero,add_zero]
  exact ⟨(hi.add hi').congr he.symm,rfl⟩

theorem original_mimic (hb : 0 < B) (hw : a*(1+B) ≤ 1) (hp : Sampled a P) :
    Mimic B (physical ha (uniform.prod P)) := by
  let _ := hp.1
  exact Quad.independent_mimic hb (hp.2.1.mono fun _ hn j => (hn j).trans (by decide))
    (sampled_mimic hp ha hw) Alignment.uniform_phase

theorem tilted_mimic (hb : 0 < B) (hw : a*(1+B) ≤ 1) (hp : Sampled a P)
    (hc : balanced P c) : Mimic B (physical ha (tilt c P)) := by
  let _ := hp.1
  let _ := Alignment.uniform_phase.1
  have hj := tilt_joint hp hc
  let _ := hj.1
  have hx := original_mimic ha hb hw hp
  have hd : physical ha (tilt c P) ≪ physical ha (uniform.prod P) := (tilt_ac c P).map (grid_measurable ha)
  have hs := Quad.phase_sums (η:=uniform) hb (sampled_mimic hp ha hw)
  refine ⟨(Measure.isProbabilityMeasure_map_iff (grid_measurable ha).aemeasurable).mpr hj.1,?_⟩
  intro n hn G hg
  obtain ⟨hsum,hi,he⟩ := hx.2 n hn G hg
  have hm := factorial_measurable_ae (Y:=id) measurable_id (hd.ae_le hs) G
  simp only [id_eq] at hm
  have ha' : a < 1 := by nlinarith
  have hi' : Integrable (rawTest ha G) (uniform.prod P) := hi.comp_measurable (grid_measurable ha)
  have ht := tilt_expectation ha G ha' hw hp hn hg hi' c
  refine ⟨hd.ae_le hsum,(integrable_map_measure hm (grid_measurable ha).aemeasurable).mpr ht.1,?_⟩
  refine Eq.trans ?_ he
  rw [physical,physical,integral_map (grid_measurable ha).aemeasurable hm,
    integral_map (grid_measurable ha).aemeasurable hi.aestronglyMeasurable]
  exact ht.2

end Mimics.Coupling

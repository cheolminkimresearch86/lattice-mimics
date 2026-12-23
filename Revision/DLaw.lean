module
public import Revision.DSeries
public import Revision.DAnchor
public import Mimics.CountMarginal
@[expose] public section
noncomputable section

/- Adapted from v1.1.0, TiltTest.lean, with the normalized derivative. -/
section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling.Derivative

set_option maxHeartbeats 800000

variable {r : ℕ} {a B : ℝ} {P : Measure Counts}
  (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ) (c : Coeff)


theorem centered_read (j : ℤ) (θ : ℝ) (N : Counts) :
    readTest ha F (θ+j) (shift j N) = readTest ha F θ N := by
  have he : grid ha (θ+j) (shift j N) = grid ha θ N := by
    rw [grid_shift]
    change (grid ha (θ+j) N).translate _ = _
    rw [translate_grid,show θ+j+ -a*j/a = θ by field_simp; ring]
  rw [readTest,readTest,he]

theorem score_term_test (hp : Sampled a P) (j : ℤ) (θ : ℝ) :
    (∫ N, (termScore c j θ N:ℂ) * readTest ha F θ N ∂P) =
    weighted ha F c P (θ+j) := by
  rw [weighted,←reindex hp j (fun N => (base c N:ℂ) * readTest ha F (θ+j) N),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with N
  rw [termScore,centered_read,Complex.ofReal_mul,mul_assoc]

theorem score_read (hp : Sampled a P) {θ : ℝ} (ht : θ ∈ Set.Ico (0:ℝ) 1) :
    (∫ N, (score c θ N:ℂ) * readTest ha F θ N ∂P) =
      ∑' j : ℤ, weighted ha F c P (θ+j) := by
  let t (j : ℤ) (N : Counts) := (termScore c j θ N:ℂ) * readTest ha F θ N
  have hi := read_int ha F hp θ
  have hh (j) : Integrable (t j) P := by
    apply hi.bdd_mul (c:=termCost c j)
      (Complex.continuous_ofReal.measurable.comp (term_score_section c θ j)).aestronglyMeasurable
    filter_upwards with N
    rw [Function.comp_apply,Complex.norm_real]
    exact termScore_bound c ht j N
  have hs : Summable (fun j => ∫ N, ‖t j N‖ ∂P) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      ((cost_summable c).mul_right (∫ N, ‖readTest ha F θ N‖ ∂P))
    intro j
    rw [←integral_const_mul]
    refine integral_mono (hh j).norm (hi.norm.const_mul _) fun N => ?_
    unfold t
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (termScore_bound c ht j N) (norm_nonneg _)
  have he (N) : (score c θ N:ℂ) * readTest ha F θ N = ∑' j, t j N := by
    rw [score,Complex.ofReal_tsum,←tsum_mul_right]
  simp_rw [he]
  rw [←integral_tsum_of_summable_integral_norm hh hs]
  exact tsum_congr fun j => score_term_test ha F c hp j θ

def rawTest (p : Joint) := readTest ha F p.1 p.2
def jointScore (p : Joint) := score c p.1 p.2

theorem joint_bound [IsProbabilityMeasure P] :
    ∀ᵐ p ∂uniform.prod P, ‖(jointScore c p:ℂ)‖ ≤ ceiling c := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae Alignment.uniform_phase.2] with p ht
  rw [jointScore,Complex.norm_real,Real.norm_eq_abs]
  exact score_bound c ht _

theorem joint_meas : Measurable (jointScore c) := score_meas c

theorem score_test_int [IsProbabilityMeasure P] (hi : Integrable (rawTest ha F) (uniform.prod P)) :
    Integrable (fun p => (jointScore c p:ℂ) * rawTest ha F p) (uniform.prod P) :=
  hi.bdd_mul (Complex.continuous_ofReal.measurable.comp (joint_meas c)).aestronglyMeasurable
    (joint_bound c)

theorem all_orders (hu : a < 1) (hw : a*(1+B) ≤ 1) (hp : Sampled a P)
    (hr : 0 < r) (hf : Box B F) (hi : Integrable (rawTest ha F) (uniform.prod P)) :
    (∫ p, (jointScore c p:ℂ) * rawTest ha F p ∂uniform.prod P) = 0 := by
  let _ := hp.1
  let _ := Alignment.uniform_phase.1
  rw [integral_prod _ (score_test_int ha F c hi)]
  refine Eq.trans ?_ (weighted_zero ha F c hu hw hp hr hf)
  rw [←integrate_lattice (weighted_int_all ha F c hp)]
  exact integral_congr_ae (Alignment.uniform_phase.2.mono fun _ ht => score_read ha F c hp ht)


end Mimics.Coupling.Derivative
end

/- Adapted from v1.1.0, TiltLaw.lean, with the normalized derivative. -/
section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling.Derivative

set_option maxHeartbeats 800000

variable {a : ℝ} {P : Measure Counts} (c : Coeff)

def epsilon := (1 + ceiling c)⁻¹
def density (p : Joint) := 1 + epsilon c * jointScore c p
def tilt (P : Measure Counts) := (uniform.prod P).withDensity fun p => ENNReal.ofReal (density c p)

theorem epsilon_pos : 0 < epsilon c := inv_pos.mpr (by linarith [ceiling_nn c])

theorem density_meas : Measurable (density c) :=
  measurable_const.add (measurable_const.mul (joint_meas _))

theorem density_pos (p : Joint) (ht : p.1 ∈ Set.Ico (0:ℝ) 1) : 0 < density c p := by
  have he : epsilon c * (1+ceiling c) = 1 :=
    inv_mul_cancel₀ (show 1+ceiling c ≠ 0 by linarith [ceiling_nn c])
  have hh : -ceiling c ≤ jointScore c p := (abs_le.mp (score_bound c ht p.2)).1
  unfold density
  nlinarith [epsilon_pos c]

theorem tilt_ac (P : Measure Counts) : tilt c P ≪ uniform.prod P :=
  withDensity_absolutelyContinuous _ _

theorem product_phase (P : Measure Counts) [IsProbabilityMeasure P] :
    ∀ᵐ p ∂uniform.prod P, p.1 ∈ Set.Ico (0:ℝ) 1 :=
  Measure.quasiMeasurePreserving_fst.ae Alignment.uniform_phase.2

theorem density_ae (P : Measure Counts) [IsProbabilityMeasure P] :
    ∀ᵐ p ∂uniform.prod P, 0 < density c p :=
  (product_phase P).mono (density_pos c)

theorem density_int (P : Measure Counts) [IsProbabilityMeasure P] :
    Integrable (density c) (uniform.prod P) := by
  let _ := Alignment.uniform_phase.1
  have hi : Integrable (jointScore c) (uniform.prod P) := by
    refine (integrable_const (ceiling c)).mono' (joint_meas c).aestronglyMeasurable ?_
    filter_upwards [joint_bound c (P:=P)] with p hp
    rwa [Complex.norm_real] at hp
  exact (integrable_const _).add (hi.const_mul _)

def slice (P : Measure Counts) (D : Set Counts) (θ : ℝ) :=
  ∫ N in D, density c (θ,N) ∂P

theorem rect (P : Measure Counts) [IsProbabilityMeasure P] {I : Set ℝ} {D : Set Counts}
    (hi : MeasurableSet I) (hd : MeasurableSet D) :
    tilt c P (I ×ˢ D) = ENNReal.ofReal (∫ θ in I, slice c P D θ ∂uniform) := by
  let _ := Alignment.uniform_phase.1
  rw [tilt,withDensity_apply _ (hi.prod hd),←ofReal_integral_eq_lintegral_ofReal
    ((density_int c P).integrableOn) ((ae_restrict_of_ae (density_ae c P)).mono fun _ h => h.le),
    ←Measure.prod_restrict,integral_prod]
  · rfl
  · rw [Measure.prod_restrict]
    exact (density_int c P).integrableOn

theorem rect_real (P : Measure Counts) [IsProbabilityMeasure P] {I : Set ℝ} {D : Set Counts}
    (hi : MeasurableSet I) (hd : MeasurableSet D) :
    (tilt c P).real (I ×ˢ D) = ∫ θ in I, slice c P D θ ∂uniform := by
  rw [Measure.real,rect c P hi hd,ENNReal.toReal_ofReal]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae Alignment.uniform_phase.2] with θ ht
  exact integral_nonneg fun N => (density_pos c (θ,N) ht).le

theorem slice_eq (P : Measure Counts) [IsProbabilityMeasure P] (D : Set Counts)
    {θ : ℝ} (ht : θ ∈ Set.Ico (0:ℝ) 1) :
    slice c P D θ = P.real D + epsilon c * ∫ N in D, score c θ N ∂P := by
  unfold slice density jointScore
  rw [integral_add (integrable_const _) ((section_int c ht).const_mul _),
    integral_const_mul,setIntegral_const,smul_eq_mul,mul_one]

theorem neutral (P : Measure Counts) [IsProbabilityMeasure P] {I : Set ℝ} {D : Set Counts}
    (hi : MeasurableSet I) (hd : MeasurableSet D)
    (hz : ∀ θ ∈ Set.Ico (0:ℝ) 1, (∫ N in D, score c θ N ∂P) = 0) :
    tilt c P (I ×ˢ D) = uniform I * P D := by
  let _ := Alignment.uniform_phase.1
  have he : slice c P D =ᵐ[uniform.restrict I] fun _ => P.real D := by
    filter_upwards [ae_restrict_of_ae Alignment.uniform_phase.2] with θ ht
    rw [slice_eq c P D ht,hz θ ht,mul_zero,add_zero]
  rw [rect c P hi hd,integral_congr_ae he,setIntegral_const,smul_eq_mul,
    ENNReal.ofReal_mul measureReal_nonneg,Measure.real,Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)]

variable {c}
theorem phase_mass (hp : Sampled a P) (hc : balanced P c) {I : Set ℝ} (hi : MeasurableSet I) :
    tilt c P (I ×ˢ Set.univ) = uniform I := by
  let _ := hp.1
  simpa only [measure_univ,mul_one] using neutral c P hi MeasurableSet.univ
    (fun θ ht => by rw [Measure.restrict_univ,score_zero hp hc ht])

theorem tilt_joint (hp : Sampled a P) (hc : balanced P c) : JointLaw (tilt c P) := by
  let _ := hp.1
  let _ := Alignment.uniform_phase.1
  refine ⟨⟨?_⟩,(tilt_ac c P).ae_le (product_phase P)⟩
  simpa using phase_mass hp hc MeasurableSet.univ

theorem uniform_marginal (hp : Sampled a P) (hc : balanced P c) :
    (tilt c P).map Prod.fst = uniform := by
  ext I hi
  rw [Measure.map_apply measurable_fst hi,←phase_mass hp hc hi]
  congr 1
  ext p
  simp


end Mimics.Coupling.Derivative
end

/- Adapted from v1.1.0, TiltSites.lean, with the normalized derivative. -/
section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling.Derivative

set_option maxHeartbeats 800000

variable {a : ℝ} {J : Measure Joint} {P : Measure Counts} {c : Coeff}

theorem tilted_sites (hp : Sampled a P) (hc : balanced P c) : sites a (tilt c P) := by
  let _ := hp.1
  intro j I hI
  rw [neutral c P hI (Binary.occupied_meas _) (fun _ ht => score_site_zero hp hc ht j),one_site hp j]


end Mimics.Coupling.Derivative
end

/- Adapted from v1.1.0, TiltSites.lean, with the normalized derivative. -/
section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling.Derivative

set_option maxHeartbeats 800000

variable {a : ℝ} {J : Measure Joint} {P : Measure Counts} {c : Coeff}

theorem tilted_simple (hp : Sampled a P) (c : Coeff) : simple (tilt c P) :=
  (tilt_ac c P).ae_le (original_simple hp)


end Mimics.Coupling.Derivative
end

/- Adapted from v1.1.0, TiltMimic.lean, with the normalized derivative. -/
section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling.Derivative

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


end Mimics.Coupling.Derivative
end

/- Adapted from v1.1.0, TiltMimic.lean, with the normalized derivative. -/
section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling.Derivative

set_option maxHeartbeats 800000

variable {r : ℕ} {a B : ℝ} {P : Measure Counts} {c : Coeff}
  (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ)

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


end Mimics.Coupling.Derivative
end

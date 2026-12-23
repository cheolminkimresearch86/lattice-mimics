module
public import Revision.DGap
public import Mimics.CountMarginal
@[expose] public section
noncomputable section

/- Adapted from v1.1.0, AnchorAverage.lean, with the normalized derivative. -/
section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling.Derivative

set_option maxHeartbeats 800000

open Sampling
variable {r : ℕ} (F : SchwartzMap (Coordinates r) ℂ)


def slide (y : ℝ) (x : Coordinates r) := (pulse y:ℂ) * F ((fun _ => y)+x)
def cost (y : ℝ) := decayCost F * ((1+‖y‖)^(2*r) * |pulse y|)
def smoothed (x : Coordinates r) := ∫ y, slide F y x

theorem slide_cont : Continuous (Function.uncurry (slide F)) := by
  exact (Complex.continuous_ofReal.comp (pulse_cont.comp continuous_fst)).mul
    (F.continuous.comp (by fun_prop : Continuous (fun z : ℝ × Coordinates r => (fun _ => z.1)+z.2)))

theorem cost_int : Integrable (cost F) := (weighted_int _).const_mul _

theorem cost_nn (y : ℝ) : 0 ≤ cost F y := mul_nonneg (decayCost_nn _) (by positivity)

theorem slide_bound (y : ℝ) (x : Coordinates r) : ‖slide F y x‖ ≤ cost F y * radial x := by
  rw [slide,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hy : ‖(fun _ : Fin r => y)‖ ≤ ‖y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => le_rfl)
  refine (mul_le_mul_of_nonneg_left ((radial_bound F _).trans (mul_le_mul_of_nonneg_left
    (radial_translate _ x hy) (decayCost_nn F))) (abs_nonneg _)).trans ?_
  unfold cost
  exact le_of_eq (by ring)

theorem slide_int (x : Coordinates r) : Integrable (fun y => slide F y x) :=
  ((cost_int F).mul_const (radial x)).mono'
    ((slide_cont F).comp (continuous_id.prodMk (continuous_const (y:=x)))).aestronglyMeasurable
    (ae_of_all _ fun y => slide_bound F y x)

theorem smoothed_cont : Continuous (smoothed F) := by
  refine continuous_of_dominated (F:=fun x y => slide F y x)
    (fun x => (slide_int F x).aestronglyMeasurable) ?_
    (pulse_int.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 F)) ?_
  · intro x
    filter_upwards with y
    rw [slide,norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (F.norm_le_seminorm ℝ _) (norm_nonneg _)
  · exact ae_of_all _ fun y => (slide_cont F).comp ((continuous_const (y:=y)).prodMk continuous_id)

theorem smoothed_bound (x : Coordinates r) : ‖smoothed F x‖ ≤ (∫ y, cost F y) * radial x := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_mul_const]
  exact integral_mono (slide_int F x).norm ((cost_int F).mul_const _) (fun y => slide_bound F y x)

theorem smoothed_int (hr : 0 < r) : Integrable (smoothed F) :=
  ((radial_integrable hr).const_mul _).mono' (smoothed_cont F).aestronglyMeasurable
    (ae_of_all _ (smoothed_bound F))


end Mimics.Coupling.Derivative
end

/- Adapted from v1.1.0, AnchorCancellation.lean, with the normalized derivative. -/
section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling.Derivative

set_option maxHeartbeats 800000

open Sampling
variable {r : ℕ} {a B : ℝ} {P : Measure Counts} (F : SchwartzMap (Coordinates r) ℂ)


theorem slide_freq (y : ℝ) (ξ : Coordinates r) :
    (∫ x, slide F y x * osc x ξ) =
    (pulse y:ℂ) * Work2.modulation y (∑ i, ξ i) * fourier F ξ := by
  change _ = _ * (∫ x, F x * osc x ξ)
  rw [←integral_const_mul,←integral_add_left_eq_self (fun x =>
    (pulse y:ℂ) * Work2.modulation y (∑ i, ξ i) * (F x * osc x ξ)) (fun _ => y)]
  apply integral_congr_ae
  filter_upwards with x
  have he : Work2.modulation y (∑ i, ξ i) * osc ((fun _ => y)+x) ξ = osc x ξ := by
    simp only [Work2.modulation,osc,←Complex.exp_add,Pi.add_apply,add_mul,sum_add_distrib,←mul_sum]
    congr 1
    push_cast
    ring
  rw [slide,←he]
  ring

theorem smoothed_freq (hr : 0 < r) (ξ : Coordinates r) :
    fourier (smoothed F) ξ =
      (∫ y, (pulse y:ℂ) * Work2.modulation y (∑ i, ξ i)) * fourier F ξ := by
  let G (y : ℝ) (x : Coordinates r) := slide F y x * osc x ξ
  have hc : Continuous (Function.uncurry G) :=
    (slide_cont F).mul (show Continuous (fun z : ℝ × Coordinates r => osc z.2 ξ)
      by unfold osc;fun_prop)
  have hi : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine ((cost_int F).mul_prod (radial_integrable hr)).mono' hc.aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Function.uncurry,G,norm_mul,osc_norm,mul_one]
    exact slide_bound _ _ _
  change (∫ x, (∫ y, slide F y x) * osc x ξ) = _
  simp_rw [←integral_mul_const]
  exact (integral_integral_swap hi).symm.trans (integral_congr_ae
    (ae_of_all _ fun y => slide_freq F y ξ))

theorem smoothed_vanish {G : SchwartzMap (Coordinates r) ℂ} (ha : 0 < a)
    (hw : a*(1+B) ≤ 1) (hG : Box B G) (hr : 0 < r) {η : Coordinates r}
    (hη : η ∈ region r a) (k : Sites r) :
    fourier (smoothed (dilated G a ha)) (η + vec k) = 0 := by
  rw [smoothed_freq _ hr]
  by_cases hh : ∀ i, |(η+vec k) i| < a*B
  · rw [pulse_gap (alias_bound hw hη k hh),zero_mul]
  · push Not at hh
    obtain ⟨i,hi⟩ := hh
    rw [dilated_band hG ha i _ hi,mul_zero]

theorem sampling_zero {G : SchwartzMap (Coordinates r) ℂ} (ha : 0 < a)
    (hw : a*(1+B) ≤ 1) (hG : Box B G) (hr : 0 < r) :
    vanishes (region r a) (fun z => smoothed (dilated G a ha) (vec z)) := by
  intro η hη
  let D := dilated G a ha
  let H (x : Coordinates r) := smoothed D x * osc x η
  have hc : Continuous H := (smoothed_cont D).mul (by unfold osc;fun_prop)
  have he (x) : ‖H x‖ = ‖smoothed D x‖ := by simp [H,osc_norm]
  have hi : Integrable H := (smoothed_int D hr).norm.mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x => (he x).le)
  have hh (k : Sites r) (_ : k ≠ 0) : fourier H (vec k) = 0 := by
    have hv := smoothed_vanish ha hw hG hr hη k
    change (∫ x, H x * osc x (vec k)) = 0
    simp only [H,mul_assoc,←osc_mul]
    exact hv
  have hu := poisson hc hi (integral_nonneg (cost_nn D))
    (fun x => (he x).le.trans (smoothed_bound D x)) hh 0
  simp only [zero_add] at hu
  have hz : (∫ x, H x) = 0 := by
    have hv := smoothed_vanish ha hw hG hr hη 0
    rw [show vec (0:Sites r) = 0 by ext; simp [vec],add_zero] at hv
    exact hv
  exact hu.tsum_eq.trans hz

theorem anchored_zero {G : SchwartzMap (Coordinates r) ℂ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hw : a*(1+B) ≤ 1) (hG : Box B G) (hr : 0 < r) (hp : Sampled a P)
    (S : Piece) : (∑' z, smoothed (dilated G a ha.1) (vec z) *
      (P.real (active z ∩ Binary.occupied S.val):ℂ)) = 0 := by
  have hs : S.val.card ≤ 3 := (card_le_card (mem_powerset.mp S.property)).trans
    (by decide : triple.card ≤ 3)
  let D := dilated G a ha.1
  have ht : Summable (fun z : Sites r => smoothed D (vec z)) :=
    Summable.of_norm_bounded ((summable_radial r).mul_left _) fun _ => smoothed_bound _ _
  exact (carrier_probability hr ha hp hs _ ht).2 (sampling_zero ha.1 hw hG hr)


end Mimics.Coupling.Derivative
end

/- Adapted from v1.1.0, AnchorMean.lean, with the normalized derivative. -/
section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling.Derivative

set_option maxHeartbeats 800000

open Sampling
variable {r : ℕ} {a B : ℝ} {P : Measure Counts}
  (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ)

def partMean (P : Measure Counts) (S : Piece) (y : ℝ) :=
  (pulse y:ℂ) * ∫ N in Binary.occupied S.val, readTest ha F y N ∂P

def rowMean (P : Measure Counts) (S : Piece) (z : Sites r) (y : ℝ) :=
  slide (dilated F a ha) y (vec z) * (P.real (active z ∩ Binary.occupied S.val):ℂ)

theorem part_series (hp : Sampled a P) (S : Piece) (y : ℝ) :
    partMean ha F P S y = ∑' z, rowMean ha F P S z y := by
  let _ := hp.1
  let W := Binary.occupied S.val
  let t (z : Sites r) := W.indicator (term a y F z)
  have hi (z) : Integrable (t z) P := (term_int _ _ _ _).indicator (Binary.occupied_meas _)
  have ht : Summable (fun z => ∫ N, ‖t z N‖ ∂P) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _ (norm_series (P:=P) ha y F)
    intro z
    refine integral_mono (hi z).norm (term_int _ _ _ _).norm fun N => ?_
    by_cases h : N ∈ W <;> simp [t,h]
  have he : W.indicator (readTest ha F y) =ᵐ[P] (fun N => ∑' z, t z N) := by
    filter_upwards [hp.2.1] with N hN
    by_cases h : N ∈ W
    · simp only [t,Set.indicator_of_mem h]
      exact (label_series ha y F hN).2
    · simp [t,h]
  rw [partMean,←integral_indicator (Binary.occupied_meas _),integral_congr_ae he,
    ←integral_tsum_of_summable_integral_norm hi ht,←tsum_mul_left]
  apply tsum_congr
  intro z
  have he' : t z = (active z ∩ W).indicator (fun _ => F (loc a y z)) := by
    funext N
    by_cases hw : N ∈ W <;> by_cases hz : N ∈ active z <;> simp [t,term,hw,hz]
  rw [he',integral_indicator_const _ ((active_meas _).inter (Binary.occupied_meas _)),
    rowMean,slide,dilated_apply,loc_eq,Complex.real_smul]
  ring

theorem row_bound [IsProbabilityMeasure P] (S : Piece) (z : Sites r) (y : ℝ) :
    ‖rowMean ha F P S z y‖ ≤ cost (dilated F a ha) y * radial (vec z) := by
  rw [rowMean,norm_mul,Complex.norm_real,Real.norm_of_nonneg measureReal_nonneg]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (slide_bound _ _ _)
  exact (measureReal_mono (Set.subset_univ _)).trans (by simp)

theorem row_meas (P : Measure Counts) (S : Piece) (z : Sites r) :
    Measurable (rowMean ha F P S z) :=
  (((slide_cont (dilated F a ha)).comp (continuous_id.prodMk (continuous_const (y:=vec z)))
    ).mul continuous_const).measurable

theorem part_int (hp : Sampled a P) (S : Piece) :
    Integrable (partMean ha F P S) := by
  let _ := hp.1
  have he : partMean ha F P S = fun y => ∑' z, rowMean ha F P S z y :=
    funext (part_series ha F hp S)
  rw [he]
  apply ((cost_int (dilated F a ha)).mul_const (∑' z : Sites r, radial (vec z))).mono'
    (Measurable.tsum (row_meas ha F P S)).aestronglyMeasurable
  filter_upwards with y
  rw [←tsum_mul_left]
  have h := (summable_radial r).mul_left (cost (dilated F a ha) y)
  have hh := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => row_bound ha F S z y (P:=P)) h
  exact (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum (fun z => row_bound ha F S z y) h)

theorem part_zero (hu : a < 1) (hw : a*(1+B) ≤ 1) (hp : Sampled a P)
    (hr : 0 < r) (hf : Box B F) (S : Piece) : (∫ y, partMean ha F P S y) = 0 := by
  let _ := hp.1
  let D := dilated F a ha
  have hi (z) : Integrable (rowMean ha F P S z) :=
    (slide_int D (vec z)).mul_const _
  have ht : Summable (fun z => ∫ y, ‖rowMean ha F P S z y‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      ((summable_radial r).mul_left (∫ y, cost D y))
    intro z
    rw [←integral_mul_const]
    exact integral_mono (hi z).norm ((cost_int D).mul_const _) (row_bound ha F S z)
  simp_rw [part_series ha F hp S]
  rw [←integral_tsum_of_summable_integral_norm hi ht]
  simp only [rowMean,integral_mul_const]
  exact anchored_zero ⟨ha,hu⟩ hw hf hr hp S


end Mimics.Coupling.Derivative
end

/- Adapted from v1.1.0, AnchorUnfold.lean, with the normalized derivative. -/
section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling.Derivative

set_option maxHeartbeats 800000

open Sampling
variable {r : ℕ} {a B : ℝ} {P : Measure Counts} (ha : 0 < a)
  (F : SchwartzMap (Coordinates r) ℂ) (c : Coeff)


def weighted (P : Measure Counts) (y : ℝ) :=
  (pulse y:ℂ) * ∫ N, (base c N:ℂ) * readTest ha F y N ∂P

theorem weighted_eq (hp : Sampled a P) (y : ℝ) :
    weighted ha F c P y = ∑ S, (c S:ℂ) * partMean ha F P S y := by
  let g (S : Piece) := (Binary.occupied S.val).indicator
    (fun N => (c S:ℂ) * readTest ha F y N)
  have he (N) : (base c N:ℂ) * readTest ha F y N = ∑ S, g S N := by
    rw [base,Complex.ofReal_sum,sum_mul]
    refine sum_congr rfl fun S _ => ?_
    by_cases h : N ∈ Binary.occupied S.val <;> simp [g,h]
  have hi (S) : Integrable (g S) P :=
    ((read_int ha F hp y).const_mul _).indicator (Binary.occupied_meas _)
  unfold weighted
  simp_rw [he]
  rw [integral_finsetSum _ (fun S _ => hi S),mul_sum]
  apply sum_congr rfl
  intro S _
  unfold g partMean
  rw [integral_indicator (Binary.occupied_meas _),integral_const_mul]
  ring

theorem weighted_int_all (hp : Sampled a P) : Integrable (weighted ha F c P) := by
  rw [funext (weighted_eq ha F c hp)]
  exact integrable_finsetSum _ fun S _ => (part_int ha F hp S).const_mul _

theorem weighted_zero (hu : a < 1) (hw : a*(1+B) ≤ 1) (hp : Sampled a P)
    (hr : 0 < r) (hf : Box B F) : (∫ y, weighted ha F c P y) = 0 := by
  simp_rw [weighted_eq ha F c hp]
  rw [integral_finsetSum _ (fun S _ => (part_int ha F hp S).const_mul _)]
  exact sum_eq_zero fun S _ => by rw [integral_const_mul,part_zero ha F hu hw hp hr hf,mul_zero]


end Mimics.Coupling.Derivative
end

module

public import Mimics.AnchorAverage
public import Mimics.AnchorGap
public import Mimics.AnchorAliases
public import Mimics.AnchorSpan

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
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

end Mimics.Coupling

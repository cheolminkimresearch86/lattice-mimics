module

public import Mimics.Weighted
public import Mimics.Factorial

@[expose] public section
/-! Paper I §2.1. The sum of absolute values is controlled before
the complex series is formed. Reuses signed parts and label measurability
from W17 GeneralOccurrence and the product estimate of FactorialExpectation. -/
noncomputable section
open MeasureTheory Set Work2.Model
open scoped ENNReal
namespace Mimics
open Tail
variable {X : Measure Config} {r : ℕ} {B : ℝ}

def absoluteMass (C : Config) (F : Coordinates r → ℂ) : ℝ≥0∞ :=
  ∑' l : Fin r ↪ C.Label, ‖F (fun i => (l i).1)‖ₑ

def absoluteSum (C : Config) (F : Coordinates r → ℂ) : ℝ :=
  ∑' l : Fin r ↪ C.Label, ‖F (fun i => (l i).1)‖

theorem measurable_absoluteMass (F : SchwartzMap (Coordinates r) ℂ) :
    Measurable (fun C => absoluteMass C F) :=
  Config.measurable_injective_sum id measurable_id F.continuous.measurable.eNorm

theorem absoluteMass_eq {C : Config} {F : Coordinates r → ℂ}
    (hs : Summable (fun l : Fin r ↪ C.Label => F (fun i => (l i).1))) :
    absoluteMass C F = ENNReal.ofReal (absoluteSum C F) := by
  unfold absoluteMass absoluteSum
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs.norm]
  simp only [ofReal_norm]

theorem absoluteMass_bound {F : Coordinates r → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hF : ∀ x, ‖F x‖ ≤ k * ∏ i, (1 + ‖x i‖)^(-(2:ℝ))) (C : Config) :
    absoluteMass C F ≤ ENNReal.ofReal k * (weightSum C)^r := by
  let w (l : C.Label) := ENNReal.ofReal ((1+‖l.1‖)^(-(2:ℝ)))
  calc
    _ ≤ ∑' l : Fin r ↪ C.Label, ENNReal.ofReal k * ∏ i, w (l i) := by
      apply tsum_le_tsum
      intro l
      have he := ENNReal.ofReal_le_ofReal (hF (fun i => (l i).1))
      let v (i : Fin r) : ℝ := (1+‖(l i).1‖)^(-(2:ℝ))
      have hv : ∀ i ∈ Finset.univ, 0 ≤ v i := fun i _ => Real.rpow_nonneg (by positivity) _
      change ‖F (fun i => (l i).1)‖ₑ ≤ ENNReal.ofReal k * ∏ i, ENNReal.ofReal (v i)
      rw [← ofReal_norm, ← ENNReal.ofReal_prod_of_nonneg hv, ← ENNReal.ofReal_mul hk]
      exact he
    _ ≤ ENNReal.ofReal k * ∑' l : Fin r → C.Label, ∏ i, w (l i) := by
      rw [ENNReal.tsum_mul_left]
      apply mul_le_mul_right
      exact tsum_comp_le_tsum_of_injective DFunLike.coe_injective (fun l : Fin r → C.Label => ∏ i, w (l i))
    _ ≤ _ := by
      rw [tensor_mass r (fun _ => w), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_right (pow_le_pow_left' (config_weight C) _) _

theorem absoluteMass_finite [IsProbabilityMeasure X] (hB : 0 < B) (hr : 0 < r)
    (h : AtOrder B X r) (F : SchwartzMap (Coordinates r) ℂ) :
    (∫⁻ C, absoluteMass C F ∂X) < ∞ := by
  obtain ⟨k,hk,hF⟩ := schwartz_product_decay F 2
  have hF' : ∀ x, ‖F x‖ ≤ k * ∏ i, (1 + ‖x i‖)^(-(2:ℝ)) := by simpa using hF
  refine lt_of_le_of_lt (lintegral_mono (absoluteMass_bound hk hF')) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (weightSum_moment hB hr h)

theorem absolute_integrable [IsProbabilityMeasure X] (hB : 0 < B) (hr : 0 < r)
    (h : AtOrder B X r) (F : SchwartzMap (Coordinates r) ℂ) :
    Integrable (fun C => absoluteSum C F) X := by
  have he : ∀ᵐ C ∂X, absoluteMass C F = ENNReal.ofReal (absoluteSum C F) := by
    filter_upwards [ae_all_orders hB hr h] with C hs
    exact absoluteMass_eq (hs r F)
  have hn (C : Config) : 0 ≤ absoluteSum C F := tsum_nonneg fun _ => norm_nonneg _
  constructor
  · apply (measurable_absoluteMass F).ennreal_toReal.aestronglyMeasurable.congr
    filter_upwards [he] with C hC
    rw [hC, ENNReal.toReal_ofReal (hn _)]
  · refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (absoluteMass_finite hB hr h F)
    filter_upwards [he] with C hC
    simp only [hC, ← ofReal_norm, Real.norm_of_nonneg (hn _)]

private theorem tsum_signed_parts {ι : Type*} (u : ι → ℝ) (hs : Summable u) :
    ((∑' i, ENNReal.ofReal (u i)).toReal - (∑' i, ENNReal.ofReal (-u i)).toReal) =
      ∑' i, u i := by
  let v := fun i => max (u i) 0
  let w := fun i => max (-u i) 0
  have hv (i) : 0 ≤ v i := le_max_right _ _
  have hw (i) : 0 ≤ w i := le_max_right _ _
  have hvs : Summable v := Summable.of_nonneg_of_le hv (fun i => max_le (le_abs_self _) (abs_nonneg _)) hs.abs
  have hws : Summable w := Summable.of_nonneg_of_le hw (fun i => max_le (neg_le_abs _) (abs_nonneg _)) hs.abs
  have ep (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
    rcases le_total x 0 with h|h <;> simp [*,ENNReal.ofReal_of_nonpos]
  rw [show (∑' i, ENNReal.ofReal (u i)) = ENNReal.ofReal (∑' i, v i) by
        simpa [v,ep] using (ENNReal.ofReal_tsum_of_nonneg hv hvs).symm,
      show (∑' i, ENNReal.ofReal (-u i)) = ENNReal.ofReal (∑' i, w i) by
        simpa [w,ep] using (ENNReal.ofReal_tsum_of_nonneg hw hws).symm,
      ENNReal.toReal_ofReal (tsum_nonneg hv), ENNReal.toReal_ofReal (tsum_nonneg hw), ← hvs.tsum_sub hws]
  exact tsum_congr fun i => by dsimp [v,w]; rcases le_total (u i) 0 with h|h <;> simp [*]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Config}

theorem factorial_measurable_ae (hX : Measurable Y)
    (hs : ∀ᵐ ω ∂P, ∀ (n : ℕ) (F : SchwartzMap (Coordinates n) ℂ),
      Summable (fun l : Fin n ↪ (Y ω).Label => F (fun i => (l i).1)))
    {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) :
    AEStronglyMeasurable (fun ω => (Y ω).factorialSum F) P := by
  let A (f : Coordinates n → ℝ) (ω : Ω) := (∑' l : Fin n ↪ (Y ω).Label,
    ENNReal.ofReal (f (fun i => (l i).1))).toReal
  let D (f : Coordinates n → ℝ) := fun ω => A f ω - A (fun x => -f x) ω
  have hD (f : Coordinates n → ℝ) (hm : Measurable f) : Measurable (D f) :=
    (Config.measurable_injective_sum Y hX (ENNReal.measurable_ofReal.comp hm)).ennreal_toReal.sub
      (Config.measurable_injective_sum Y hX (ENNReal.measurable_ofReal.comp hm.neg)).ennreal_toReal
  let R := D (fun x => (F x).re)
  let I := D (fun x => (F x).im)
  have hm : Measurable (fun ω => (R ω : ℂ) + (I ω : ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp (hD _ (Complex.continuous_re.measurable.comp F.continuous.measurable))).add
      ((Complex.continuous_ofReal.measurable.comp (hD _ (Complex.continuous_im.measurable.comp F.continuous.measurable))).mul_const _)
  apply hm.aestronglyMeasurable.congr
  filter_upwards [hs] with ω hω
  let a := fun l : Fin n ↪ (Y ω).Label => F (fun i => (l i).1)
  have ha : Summable a := hω n F
  have hR : R ω = (∑' l, a l).re := (tsum_signed_parts (fun l => (a l).re)
    (Complex.reCLM.hasSum ha.hasSum).summable).trans (Complex.re_tsum ha).symm
  have hI : I ω = (∑' l, a l).im := (tsum_signed_parts (fun l => (a l).im)
    (Complex.imCLM.hasSum ha.hasSum).summable).trans (Complex.im_tsum ha).symm
  rw [hR,hI,Complex.re_add_im]
  rfl


theorem factorial_integrable [IsProbabilityMeasure X] (hB : 0 < B) (hr : 0 < r)
    (h : AtOrder B X r) (F : SchwartzMap (Coordinates r) ℂ) :
    Integrable (fun C => C.factorialSum F) X := by
  have hs := ae_all_orders hB hr h
  apply (absolute_integrable hB hr h F).mono'
    (factorial_measurable_ae (Y := id) measurable_id hs F)
  filter_upwards [hs] with C hC
  exact norm_tsum_le_tsum_norm (hC r F).norm

/-- The three assertions have different quantifiers. The pointwise
series converge on one set. Integrability uses the matched order. -/
theorem schwartz_of_order [IsProbabilityMeasure X] (hB : 0 < B) (hr : 0 < r)
    (h : AtOrder B X r) (F : SchwartzMap (Coordinates r) ℂ) :
    (∀ᵐ C ∂X, Summable (fun l : Fin r ↪ C.Label => ‖F (fun i => (l i).1)‖)) ∧
    Integrable (fun C => absoluteSum C F) X ∧
    Integrable (fun C => C.factorialSum F) X := by
  refine ⟨?_, absolute_integrable hB hr h F, factorial_integrable hB hr h F⟩
  filter_upwards [ae_all_orders hB hr h] with C hC
  exact (hC r F).norm

end Mimics

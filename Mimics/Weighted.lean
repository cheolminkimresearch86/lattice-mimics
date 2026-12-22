module

public import Mimics.Boxes

@[expose] public section
/-! W17 FactorialExpectation, adapted to nonstationary laws.
Only a bound uniform in the location is used. -/
noncomputable section
open MeasureTheory Set Filter Work2.Model
open scoped ENNReal
namespace Mimics
namespace Tail

def cell (j : ℤ) : Set ℝ := Icc (j:ℝ) ((j:ℝ)+1)
def weight (j : ℤ) : ℝ := 4/(1+|(j:ℝ)|)^2

theorem weight_nn (j : ℤ) : 0 ≤ weight j := by unfold weight; positivity

theorem weight_summable : Summable weight := by
  have h := ((Real.summable_one_div_int_pow (p := 2)).mpr (by decide)).mul_left 4
  apply Summable.of_norm_bounded_eventually h
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with j hj
  rw [Real.norm_of_nonneg (weight_nn j)]
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  dsimp [weight]
  rw [mul_one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_ne_zero hj')
  nlinarith [abs_nonneg (j:ℝ), sq_abs (j:ℝ)]

theorem point_weight (x : ℝ) :
    (1+‖x‖)^(-(2:ℝ)) ≤ weight ⌊x⌋ := by
  have hl := Int.floor_le x
  have hr := Int.lt_floor_add_one x
  have hb : |(⌊x⌋:ℝ)| ≤ |x|+1 := abs_le.mpr ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, ← one_div]
  unfold weight
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hb' : (1+|(⌊x⌋:ℝ)|)^2 ≤ (2*(1+|x|))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg x]) 2
  nlinarith

theorem config_weight (C : Config) :
    (∑' l : C.Label, ENNReal.ofReal ((1+‖l.1‖)^(-(2:ℝ)))) ≤
      ∑' j : ℤ, ENNReal.ofReal (weight j) * C.count (cell j) := by
  classical
  simp_rw [C.count_eq_labelSum, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  apply tsum_le_tsum
  intro l
  have hm : l.1 ∈ cell ⌊l.1⌋ := ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  calc
    _ ≤ ENNReal.ofReal (weight ⌊l.1⌋) := ENNReal.ofReal_le_ofReal (point_weight _)
    _ = ENNReal.ofReal (weight ⌊l.1⌋) * (cell ⌊l.1⌋).indicator (fun _ => (1:ℝ≥0∞)) l.1 := by rw [indicator_of_mem hm]; simp
    _ ≤ _ := le_tsum (fun a => ENNReal.ofReal (weight a) * (cell a).indicator (fun _ => (1:ℝ≥0∞)) l.1) ⌊l.1⌋

def weightSum (C : Config) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (weight j) * C.count (cell j)

theorem measurable_weightSum : Measurable weightSum :=
  Measurable.tsum fun _ => measurable_const.mul
    (Config.measurable_count measurableSet_Icc)

theorem weightSum_moment {X : Measure Config} [IsProbabilityMeasure X]
    {r : ℕ} {B : ℝ} (hB : 0 < B) (hr : 0 < r) (h : AtOrder B X r) :
    (∫⁻ C, (weightSum C)^r ∂X) < ∞ := by
  obtain ⟨_,g,_⟩ := envelope_exists hB 1
  let a (j : ℤ) := ENNReal.ofReal (weight j)
  let N (j : ℤ) (C : Config) := C.count (cell j)
  let M := ENNReal.ofReal (momentCap g r)
  have ha : (∑' j, a j) ≠ ∞ := by
    change (∑' j, ENNReal.ofReal (weight j)) ≠ ∞
    rw [← ENNReal.ofReal_tsum_of_nonneg weight_nn weight_summable]
    exact ENNReal.ofReal_ne_top
  have hN (j : ℤ) : Measurable (N j) := Config.measurable_count measurableSet_Icc
  have hprod (s : Fin r → ℤ) : (∫⁻ C, ∏ i, N (s i) C ∂X) ≤ M :=
    product_uniform hr h g (fun i => (s i : ℝ))
  have hfun (C : Config) : (weightSum C)^r =
      ∑' s : Fin r → ℤ, (∏ i, a (s i)) * ∏ i, N (s i) C := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [tensor_mass r (fun _ j => a j * N j C)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  simp_rw [hfun]
  rw [lintegral_tsum (f:=fun s : Fin r → ℤ => fun C => (∏ i, a (s i)) * ∏ i, N (s i) C)
    (fun s => (measurable_const.mul (Finset.measurable_prod _ (fun i _ => hN (s i)))).aemeasurable)]
  calc
    _ ≤ ∑' s : Fin r → ℤ, (∏ i, a (s i)) * M := by
      apply tsum_le_tsum
      intro s
      dsimp only
      rw [lintegral_const_mul _ (f:=fun C => ∏ i, N (s i) C)
        (Finset.measurable_prod _ (fun i _ => hN (s i)))]
      exact mul_le_mul_right (hprod s) _
    _ = (∑' j, a j)^r * M := by
      rw [ENNReal.tsum_mul_right, tensor_mass r (fun _ => a)]
      simp
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ha.lt_top) ENNReal.ofReal_lt_top

theorem temperate_of_weightSum {C : Config} (hf : weightSum C < ∞) :
    C.countingMeasure.HasTemperateGrowth := by
  refine ⟨2, ?_, ?_⟩
  · exact (by fun_prop : Measurable (fun x : ℝ => (1+‖x‖)^(-((2:ℕ):ℝ)))).aestronglyMeasurable
  unfold HasFiniteIntegral
  rw [C.lintegral_countingMeasure]
  refine lt_of_le_of_lt (le_trans ?_ (config_weight C)) hf
  apply tsum_le_tsum
  intro l
  simp only [← ofReal_norm, Real.norm_of_nonneg (by positivity :
    0 ≤ (1+‖l.1‖)^(-(2:ℝ))), Nat.cast_ofNat, le_refl]

end Tail
open Tail
variable {X : Measure Config} [IsProbabilityMeasure X] {r : ℕ} {B : ℝ}

/-- The conull set is common to every order and every Schwartz test.
Even one matched positive order suffices for this pointwise conclusion. -/
theorem ae_temperate_of_order (hB : 0 < B) (hr : 0 < r) (h : AtOrder B X r) :
    ∀ᵐ C ∂X, C.countingMeasure.HasTemperateGrowth := by
  filter_upwards [ae_lt_top (measurable_weightSum.pow_const r)
    (weightSum_moment hB hr h).ne] with C hC
  apply temperate_of_weightSum
  by_contra! ht
  have he : weightSum C = ∞ := top_unique ht
  change (weightSum C)^r < ∞ at hC
  rw [he, ENNReal.top_pow hr.ne'] at hC
  exact lt_irrefl _ hC

theorem ae_all_orders (hB : 0 < B) (hr : 0 < r) (h : AtOrder B X r) :
    ∀ᵐ C ∂X, ∀ (n : ℕ) (F : SchwartzMap (Coordinates n) ℂ),
      Summable (fun l : Fin n ↪ C.Label => F (fun i => (l i).1)) := by
  filter_upwards [ae_temperate_of_order hB hr h] with C hC
  let _ := hC
  exact fun _ F => C.summable_factorial F

end Mimics

module

public import Work2.FactorialStatistics
public import Work2.LocalMoments
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

/-! Absolute factorial-moment estimates from unit cell counts for a stationary
random counting measure. No independence of the cells is used. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace Work2.Model

private theorem tsum_tensor {I : Type*} (w : I → ℝ≥0∞) (n : ℕ) :
    (∑' s : Fin n → I, ∏ i, w (s i)) = (∑' i, w i)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right, pow_succ']
    
private theorem prod_le_sum_pow {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ≥0∞) :
    ∏ i, v i ≤ ∑ i, (v i)^n := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨k,_,h⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  calc
    _ ≤ ∏ _ : Fin n, v k := Finset.prod_le_prod (fun i hi => h i hi)
    _ = (v k)^n := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun i => (v i)^n) (fun _ _ => zero_le) (Finset.mem_univ k)

private def cell (j : ℤ) : Set ℝ := Icc (j:ℝ) ((j:ℝ)+1)
private def weight (j : ℤ) : ℝ := 4/(1+|(j:ℝ)|)^2

private theorem weight_nn (j : ℤ) : 0 ≤ weight j := by unfold weight; positivity

private theorem weight_summable : Summable weight := by
  have h := ((Real.summable_one_div_int_pow (p := 2)).mpr (by decide)).mul_left 4
  apply Summable.of_norm_bounded_eventually h
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with j hj
  rw [Real.norm_of_nonneg (weight_nn j)]
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  dsimp [weight]
  rw [mul_one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_ne_zero hj')
  nlinarith [abs_nonneg (j:ℝ), sq_abs (j:ℝ)]

private theorem point_weight (x : ℝ) :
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

private theorem config_weight (C : Config) :
    (∑' l : C.Label, ENNReal.ofReal ((1+‖l.1‖)^(-(2:ℝ)))) ≤
      ∑' j : ℤ, ENNReal.ofReal (weight j) * C.count (cell j) := by
  classical
  simp_rw [C.count_eq_labelSum, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro l
  have hm : l.1 ∈ cell ⌊l.1⌋ := ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  calc
    _ ≤ ENNReal.ofReal (weight ⌊l.1⌋) := ENNReal.ofReal_le_ofReal (point_weight _)
    _ = ENNReal.ofReal (weight ⌊l.1⌋) * (cell ⌊l.1⌋).indicator (fun _ => (1:ℝ≥0∞)) l.1 := by rw [indicator_of_mem hm]; simp
    _ ≤ _ := le_tsum (fun a => ENNReal.ofReal (weight a) * (cell a).indicator (fun _ => (1:ℝ≥0∞)) l.1) ⌊l.1⌋

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

private theorem cell_lintegral (hX : Measurable X) (hs : Stationary P X) (n : ℕ) (j : ℤ) :
    (∫⁻ ω, ((X ω).count (cell j))^n ∂P) =
      ∫⁻ ω, ((X ω).count (cell 0))^n ∂P := by
  let f (C : Config) := (C.count (cell 0))^n
  have hf : Measurable f := (Config.measurable_count measurableSet_Icc).pow_const _
  have he := congrArg (fun μ => ∫⁻ C, f C ∂μ) (hs (-(j:ℝ)))
  change (∫⁻ C, f C ∂P.map (fun ω => (X ω).translate (-(j:ℝ)))) =
    ∫⁻ C, f C ∂P.map X at he
  have ht : Measurable (fun ω => (X ω).translate (-(j:ℝ))) := (Config.measurable_translate _).comp hX
  rw [lintegral_map hf ht, lintegral_map hf hX] at he
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro ω
  dsimp [f]
  rw [Config.count_translate]
  congr 2
  ext x
  simp [cell, add_comm]

private theorem cell_moment_ne_top (n : ℕ) (hm : LocalMoment P X n) :
    (∫⁻ ω, ((X ω).count (cell 0))^n ∂P) ≠ ∞ := by
  have hf := (hm (0:ℝ) 1).hasFiniteIntegral
  apply ne_top_of_lt (lt_of_eq_of_lt ?_ hf)
  apply lintegral_congr
  intro ω
  simp only [cell,Int.cast_zero,zero_add, Config.realCount, ← ofReal_norm_eq_enorm,
    Real.norm_of_nonneg (pow_nonneg ENNReal.toReal_nonneg _),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ((X ω).count_Icc_ne_top _ _)]

private def weightedCells (C : Config) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (weight j) * C.count (cell j)

private theorem finite_weighted_cells (hX : Measurable X) (hs : Stationary P X) {n : ℕ}
    (hn : 0 < n) (hm : LocalMoment P X n) :
    (∫⁻ ω, (weightedCells (X ω))^n ∂P) < ∞ := by
  let a (j : ℤ) := ENNReal.ofReal (weight j)
  let N (j : ℤ) (ω : Ω) := (X ω).count (cell j)
  let M := ∫⁻ ω, (N 0 ω)^n ∂P
  have ha : (∑' j, a j) ≠ ∞ := by
    change (∑' j, ENNReal.ofReal (weight j)) ≠ ∞
    rw [← ENNReal.ofReal_tsum_of_nonneg weight_nn weight_summable]
    exact ENNReal.ofReal_ne_top
  have hM : M ≠ ∞ := cell_moment_ne_top _ hm
  have hN (j : ℤ) : Measurable (N j) := (Config.measurable_count measurableSet_Icc).comp hX
  have hprod (s : Fin n → ℤ) :
      (∫⁻ ω, ∏ i, N (s i) ω ∂P) ≤ (n:ℝ≥0∞) * M := by
    calc
      _ ≤ ∫⁻ ω, ∑ i, (N (s i) ω)^n ∂P := lintegral_mono fun _ => prod_le_sum_pow hn _
      _ = ∑ i, ∫⁻ ω, (N (s i) ω)^n ∂P := lintegral_finsetSum _ (f:=fun i ω => (N (s i) ω)^n) (fun i _ => (hN (s i)).pow_const _)
      _ = _ := by simp_rw [show ∀ j, (∫⁻ ω, (N j ω)^n ∂P) = M from cell_lintegral hX hs n]; simp
  have hfun (ω : Ω) : (weightedCells (X ω))^n =
      ∑' s : Fin n → ℤ, (∏ i, a (s i)) * ∏ i, N (s i) ω := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (tsum_tensor (fun j => a j * N j ω) _).symm
  simp_rw [hfun]
  rw [lintegral_tsum (f:=fun s : Fin n → ℤ => fun ω => (∏ i, a (s i)) * ∏ i, N (s i) ω) (fun s => (measurable_const.mul (Finset.measurable_prod _ (fun i _ => hN (s i)))).aemeasurable)]
  calc
    _ ≤ ∑' s : Fin n → ℤ, (∏ i, a (s i)) * ((n:ℝ≥0∞)*M) := by
      apply ENNReal.tsum_le_tsum
      intro s
      rw [lintegral_const_mul _ (f:=fun ω => ∏ i, N (s i) ω) (Finset.measurable_prod _ (fun i _ => hN (s i)))]
      exact mul_le_mul_right (hprod s) _
    _ = (∑' j, a j)^n * ((n:ℝ≥0∞)*M) := by rw [ENNReal.tsum_mul_right, tsum_tensor]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ha.lt_top) (ENNReal.mul_lt_top (by simp) hM.lt_top)

private theorem factorial_envelope {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (C : Config),
      Summable (fun l : Fin n ↪ C.Label => F (fun i => (l i).1)) →
      ‖C.factorialSum F‖ₑ ≤ K * (weightedCells C)^n := by
  obtain ⟨k,hk,hF⟩ := schwartz_product_decay F 2
  refine ⟨ENNReal.ofReal k, ENNReal.ofReal_ne_top, ?_⟩
  intro C h
  let w (l : C.Label) := ENNReal.ofReal ((1+‖l.1‖)^(-(2:ℝ)))
  calc
    _ ≤ ∑' l : Fin n ↪ C.Label, ENNReal.ofReal ‖F (fun i => (l i).1)‖ := by
      rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) h.norm]
      exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm h.norm)
    _ ≤ ∑' l : Fin n ↪ C.Label, ENNReal.ofReal k * ∏ i, w (l i) := by
      apply ENNReal.tsum_le_tsum
      intro l
      have he := ENNReal.ofReal_le_ofReal (hF (fun i => (l i).1))
      let v (i : Fin n) : ℝ := (1+‖(l i).1‖)^(-(2:ℝ))
      have hv : ∀ i ∈ Finset.univ, 0 ≤ v i := fun i _ => Real.rpow_nonneg (by positivity) _
      change _ ≤ ENNReal.ofReal k * ∏ i, ENNReal.ofReal (v i)
      rw [← ENNReal.ofReal_prod_of_nonneg hv, ← ENNReal.ofReal_mul hk]
      exact he
    _ ≤ ENNReal.ofReal k * ∑' l : Fin n → C.Label, ∏ i, w (l i) := by
      rw [ENNReal.tsum_mul_left]
      apply mul_le_mul_right
      exact ENNReal.tsum_comp_le_tsum_of_injective DFunLike.coe_injective (fun l : Fin n → C.Label => ∏ i, w (l i))
    _ ≤ _ := by
      rw [tsum_tensor]
      exact mul_le_mul_right (pow_le_pow_left' (config_weight C) _) _

/-- Arbitrary stationary configurations with a local moment admit the
absolute factorial estimates. No support-lattice hypothesis enters here. -/
theorem hasFiniteIntegral_factorial (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) {n : ℕ} (hn : 0 < n) (hm : LocalMoment P X n)
    (F : SchwartzMap (Coordinates n) ℂ) :
    HasFiniteIntegral (fun ω => (X ω).factorialSum F) P := by
  obtain ⟨K,hK,hb⟩ := factorial_envelope F
  calc
    _ ≤ ∫⁻ ω, K * (weightedCells (X ω))^n ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_summable_factorials hX hu] with ω hω
      exact hb _ (hω n F)
    _ < ∞ := by rw [lintegral_const_mul' _ _ hK]; exact ENNReal.mul_lt_top hK.lt_top (finite_weighted_cells hX hs hn hm)

/-- On the half lattice the measurability theorem completes Bochner
integrability for every Schwartz test of the appropriate positive order. -/
theorem integrable_factorial (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    {n : ℕ} (hn : 0 < n) (hm : LocalMoment P X n) (F : SchwartzMap (Coordinates n) ℂ) :
    Integrable (fun ω => (X ω).factorialSum F) P :=
  ⟨aeStronglyMeasurable_factorial hX hu hl F, hasFiniteIntegral_factorial hX hs hu hn hm F⟩

#print axioms Work2.Model.hasFiniteIntegral_factorial
#print axioms Work2.Model.integrable_factorial
end Work2.Model

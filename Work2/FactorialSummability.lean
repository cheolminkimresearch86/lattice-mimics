module

public import Work2.Intensity
public import Work2.FactorialFibers

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! A single integrable polynomial-decay weight on the sampled one-dimensional
counting measure gives absolute convergence of every finite-order Schwartz
occurrence sum. The full Cartesian product majorizes the injective tuples. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace Work2.Model

private theorem prod_weight_summable {A : Type*} (w : A → ℝ) (hw : Summable w)
    (hn : 0 ≤ w) (n : ℕ) :
    Summable (fun x : Fin n → A => ∏ i, w (x i)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    apply (Fin.consEquiv (fun _ : Fin (n+1) => A)).summable_iff.mp
    have h := hw.mul_of_nonneg ih hn (fun _ => Finset.prod_nonneg (fun _ _ => hn _))
    apply h.congr
    intro x
    change w x.1 * ∏ i, w (x.2 i) = ∏ i, w (Fin.cons (α := fun _ => A) x.1 x.2 i)
    simp [Fin.prod_univ_succ]

theorem schwartz_product_decay {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Coordinates n,
      ‖F x‖ ≤ K * ∏ i, (1 + ‖x i‖)^(-(k:ℝ)) := by
  let d := k*n
  let A := (SchwartzMap.seminorm ℝ 0 0) F
  let B := (SchwartzMap.seminorm ℝ d 0) F
  let K := 2^d * (A+B)
  have hK : 0 ≤ K := by dsimp [K,A,B]; positivity
  refine ⟨K, hK, ?_⟩
  intro x
  have h := pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := d)
    (norm_nonneg x) (norm_nonneg (F x)) (F.norm_le_seminorm ℝ x)
    (by simpa [B] using F.norm_pow_mul_le_seminorm ℝ d x)
  simp only [pow_zero, one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
  change (1 + ‖x‖) ^ (-(d:ℝ)) ≤ ∏ i, (1+‖x i‖)^(-(k:ℝ))
  have e : -(d:ℝ) = -(k:ℝ)*(n:ℝ) := by dsimp [d]; push_cast; ring
  rw [e, Real.rpow_mul (by positivity), Real.rpow_natCast]
  calc
    _ = ∏ _ : Fin n, (1+‖x‖)^(-(k:ℝ)) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_pi_norm x i]) (neg_nonpos.mpr (Nat.cast_nonneg _)))

theorem Config.summable_factorial {n : ℕ} (C : Config)
    [hT : C.countingMeasure.HasTemperateGrowth] (F : SchwartzMap (Coordinates n) ℂ) :
    Summable (fun l : Fin n ↪ C.Label => F (fun i => (l i).1)) := by
  obtain ⟨k,hk⟩ := hT.exists_integrable
  let w (l : C.Label) := (1 + ‖l.1‖)^(-(k:ℝ))
  have hn : 0 ≤ w := by intro l; dsimp [w]; positivity
  have hsum : Summable w := by
    let a (l : C.Label) : NNReal := ⟨w l, hn l⟩
    apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := a)).mp
    have hmass := hk.hasFiniteIntegral
    unfold HasFiniteIntegral at hmass
    rw [C.lintegral_countingMeasure] at hmass
    have he (l : C.Label) : ‖(1+‖l.1‖)^(-(k:ℝ))‖ₑ = (a l : ℝ≥0∞) := by
      rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (hn l)]
      change ENNReal.ofReal ((a l : NNReal) : ℝ) = _
      simp
    simpa only [he] using hmass.ne
  obtain ⟨K,hK,h⟩ := schwartz_product_decay F k
  have all : Summable (fun l : Fin n → C.Label => F (fun i => (l i).1)) :=
    Summable.of_norm_bounded ((prod_weight_summable w hsum hn n).mul_left K)
      (fun l => h (fun i => (l i).1))
  exact all.comp_injective DFunLike.coe_injective

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem ae_summable_factorials (hX : Measurable X) (hu : UnitIntensity P X) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (F : SchwartzMap (Coordinates n) ℂ),
      Summable (fun l : Fin n ↪ (X ω).Label => F (fun i => (l i).1)) := by
  filter_upwards [ae_temperate hX hu] with ω h
  letI := h
  exact fun _ F => (X ω).summable_factorial F

#print axioms schwartz_product_decay
#print axioms Config.summable_factorial
#print axioms ae_summable_factorials
end Work2.Model

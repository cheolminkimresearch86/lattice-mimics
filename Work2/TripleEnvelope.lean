module

public import Work2.SineFourier
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Absolute convergence of the continuous and lattice three-point envelopes in Section 3.
Pointwise, the smallest of three half-powers can be absorbed by the two larger half-powers;
the three resulting pair products have integrable exponent 3/2 in each free coordinate. -/

open MeasureTheory
namespace Work2

private noncomputable def halfWeight (x : ℝ) := (1 + |x|) ^ (-(1/2) : ℝ)

private lemma halfWeight_pow (x : ℝ) (n : ℕ) :
    halfWeight x ^ n = (1 + |x|) ^ (-(1/2) * (n : ℝ)) := by
  exact (Real.rpow_mul_natCast (by positivity) _ _).symm

private lemma halfWeight_sq (x : ℝ) : halfWeight x ^ 2 = 1 / (1 + |x|) := by
  rw [halfWeight_pow]
  norm_num [Real.rpow_neg_one]

private lemma halfWeight_cube (x : ℝ) : halfWeight x ^ 3 = (1 + |x|) ^ (-(3/2) : ℝ) := by
  rw [halfWeight_pow]
  norm_num

private lemma pairCube (a b c : ℝ) (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c)
    (hca : c ≤ a) (hcb : c ≤ b) :
    a^2*b^2*c^2 ≤ a^3*b^3 := by
  calc
    a^2*b^2*c^2 = a^2*b^2*(c*c) := by ring
    _ ≤ a^2*b^2*(a*b) := by gcongr
    _ = a^3*b^3 := by ring

private lemma threeCube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a^2*b^2*c^2 ≤ a^3*b^3 + a^3*c^3 + b^3*c^3 := by
  have hab : 0 ≤ a^3*b^3 := by positivity
  have hac : 0 ≤ a^3*c^3 := by positivity
  have hbc : 0 ≤ b^3*c^3 := by positivity
  rcases le_total a b with h | h
  · rcases le_total c a with h' | h'
    · linarith [pairCube a b c ha hb hc h' (h'.trans h)]
    · nlinarith only [pairCube b c a hb hc ha h h', hab, hac]
  · rcases le_total c b with h' | h'
    · linarith [pairCube a b c ha hb hc (h'.trans h) h']
    · nlinarith only [pairCube a c b ha hc hb h h', hab, hbc]

noncomputable def tripleEnvelope (x y : ℝ) : ℝ :=
  1 / (1 + |x|) * (1 / (1 + |y|)) * (1 / (1 + |x-y|))

private lemma envelope_cube_bound (x y : ℝ) :
    tripleEnvelope x y ≤ halfWeight x^3*halfWeight y^3 +
    halfWeight x^3*halfWeight (x-y)^3 + halfWeight y^3*halfWeight (x-y)^3 := by
  simpa only [tripleEnvelope, halfWeight_sq] using threeCube (halfWeight x)
    (halfWeight y) (halfWeight (x-y)) (by unfold halfWeight; positivity)
    (by unfold halfWeight; positivity) (by unfold halfWeight; positivity)

theorem integrable_tripleEnvelope : Integrable (fun z : ℝ × ℝ => tripleEnvelope z.1 z.2) := by
  let f : ℝ → ℝ := fun x => halfWeight x ^ 3
  have hf : Integrable f := by
    simpa [f, halfWeight_cube, Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3/2) (by norm_num))
  have hp := hf.mul_prod hf
  have hq := ((measurePreserving_prod_sub (volume : Measure ℝ) volume).integrable_comp
    hp.aestronglyMeasurable).mpr hp
  have hr := ((measurePreserving_prod_sub_swap (volume : Measure ℝ) volume).integrable_comp
    hp.aestronglyMeasurable).mpr hp
  refine ((hp.add hq).add hr).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold tripleEnvelope
    fun_prop
  · change ‖tripleEnvelope z.1 z.2‖ ≤ f z.1*f z.2 + f z.1*f (z.2-z.1) + f z.2*f (z.1-z.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ tripleEnvelope z.1 z.2 by unfold tripleEnvelope; positivity)]
    simpa only [f, halfWeight, abs_sub_comm z.2 z.1] using envelope_cube_bound z.1 z.2

private lemma summable_halfWeight_cube :
    Summable (fun j : ℤ => halfWeight ((j:ℝ)/2)^3) := by
  let e : ℝ := -(3/2)
  have h := (Real.summable_abs_int_rpow (b := 3/2) (by norm_num)).mul_right
    ((2:ℝ) ^ e)⁻¹
  apply h.of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with j hj
  have hcast : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  have hp : 0 < |(j:ℝ)|/2 := by positivity
  rw [halfWeight_cube, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    (1 + |(j:ℝ)|/2)^(-(3/2):ℝ) ≤ (|(j:ℝ)|/2)^e :=
      Real.rpow_le_rpow_of_nonpos hp (by linarith) (by norm_num [e])
    _ = _ := by rw [Real.div_rpow (abs_nonneg _) (by norm_num)]; rfl

set_option maxHeartbeats 800000 in
theorem summable_tripleEnvelope :
    Summable (fun z : ℤ × ℤ => tripleEnvelope ((z.1:ℝ)/2) ((z.2:ℝ)/2)) := by
  let f : ℤ → ℝ := fun i => halfWeight ((i:ℝ)/2)^3
  have hf : Summable f := summable_halfWeight_cube
  have hf0 : ∀ i, 0 ≤ f i := by intro i; dsimp [f, halfWeight]; positivity
  have hp : Summable (fun z : ℤ × ℤ => f z.1 * f z.2) := hf.mul_of_nonneg hf hf0 hf0
  have hq : Summable (fun z : ℤ × ℤ => f z.1 * f (z.2-z.1)) :=
    by
      have h := (MeasurableEquiv.shearSubRight ℤ).toEquiv.summable_iff (f := fun z : ℤ × ℤ => f z.1 * f z.2)
      exact h.mpr hp
  have hr : Summable (fun z : ℤ × ℤ => f z.2 * f (z.1-z.2)) :=
    (Equiv.prodComm ℤ ℤ).summable_iff (f := fun z : ℤ × ℤ => f z.1 * f (z.2-z.1)) |>.mpr hq
  apply ((hp.add hq).add hr).of_norm_bounded
  intro z
  change ‖tripleEnvelope ((z.1:ℝ)/2) ((z.2:ℝ)/2)‖ ≤ f z.1*f z.2 + f z.1*f (z.2-z.1) +
    f z.2*f (z.1-z.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold tripleEnvelope; positivity)]
  simpa only [f, halfWeight, Int.cast_sub, sub_div, abs_sub_comm ((z.2:ℝ)/2) ((z.1:ℝ)/2)]
    using envelope_cube_bound ((z.1:ℝ)/2) ((z.2:ℝ)/2)

theorem abs_scaled_triangle_le (r x y : ℝ) (hr : 1/2 ≤ r) :
    |sineKernel (r*x) * sineKernel (r*y) * sineKernel (r*(x-y))| ≤ 8 * tripleEnvelope x y := by
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (2/(1+|x|)) * (2/(1+|y|)) * (2/(1+|x-y|)) := by
      gcongr <;> apply abs_sineKernel_scaled_le _ _ hr
    _ = _ := by unfold tripleEnvelope; ring

#print axioms Work2.integrable_tripleEnvelope
#print axioms Work2.summable_tripleEnvelope
#print axioms Work2.abs_scaled_triangle_le

end Work2

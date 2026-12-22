module

public import Mathlib.MeasureTheory.Measure.Sub
public import Mimics.Spec65
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-! §6.6. A common submeasure for a translation-closed class of moment
solutions. No invariance or absolute continuity of the rival is used. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Mimics

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} {T : Set (Ω → ℂ)}

/-- Subtract a fixed reference part and renormalize while preserving all tests. -/
theorem peel (hp : Solution P T P) (hq : Solution P T Q)
    {c : ℝ} (h0 : 0 < c) (h1 : c < 1)
    (h : ENNReal.ofReal c • P ≤ Q) :
    ∃ R, Solution P T R ∧ Q = ENNReal.ofReal c • P + ENNReal.ofReal (1-c) • R := by
  have : IsProbabilityMeasure P := hp.1
  have : IsProbabilityMeasure Q := hq.1
  have : IsFiniteMeasure (ENNReal.ofReal c • P) := ⟨by simp [smul_apply, smul_eq_mul]⟩
  let A := ENNReal.ofReal c • P
  let D := Q - A
  have hd : D + A = Q := Measure.sub_add_cancel_of_le h
  have hb : 0 < 1-c := sub_pos.mpr h1
  have hd1 : D univ = ENNReal.ofReal (1-c) := by
    dsimp [D,A]
    rw [Measure.sub_apply MeasurableSet.univ h, smul_apply, smul_eq_mul,
        measure_univ, measure_univ, mul_one, ENNReal.ofReal_sub _ h0.le, ENNReal.ofReal_one]
  let R := ENNReal.ofReal (1-c)⁻¹ • D
  have hr : IsProbabilityMeasure R := by
    constructor
    dsimp only [R]
    rw [smul_apply, smul_eq_mul, hd1, ENNReal.ofReal_inv_of_pos hb,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hb) ENNReal.ofReal_ne_top]
  have hdR : ENNReal.ofReal (1-c) • R = D := by
    dsimp only [R]
    rw [smul_smul, ← ENNReal.ofReal_mul hb.le, mul_inv_cancel₀ hb.ne',
      ENNReal.ofReal_one, one_smul]
  refine ⟨R, ⟨hr, ?_⟩, by rw [hdR, add_comm]; exact hd.symm⟩
  intro f hf
  have hi : Integrable f D := (hq.2 f hf).1.mono_measure Measure.sub_le
  have hj : Integrable f A := (hp.2 f hf).1.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hi.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  have he : (∫ x, f x ∂D) + c • (∫ x, f x ∂P) = ∫ x, f x ∂P := by
    calc
      _ = (∫ x, f x ∂D) + ∫ x, f x ∂A := by
        dsimp only [A]
        rw [integral_smul_measure, ENNReal.toReal_ofReal h0.le]
      _ = _ := by rw [← integral_add_measure hi hj, hd, (hq.2 f hf).2]
  apply smul_right_injective ℂ hb.ne'
  change (1-c) • (∫ x, f x ∂R) = (1-c) • (∫ x, f x ∂P)
  calc
    _ = ∫ x, f x ∂(ENNReal.ofReal (1-c) • R) := by
      rw [integral_smul_measure (μ := R) f (ENNReal.ofReal (1-c)), ENNReal.toReal_ofReal hb.le]
    _ = _ := by rw [hdR, sub_smul, one_smul, eq_sub_iff_add_eq]; exact he

/-- A class of probability measures closed under removing a dominated
reference fraction and rescaling the remainder. -/
def Removable (P : Measure Ω) (S : Measure Ω → Prop) : Prop :=
  ∀ R, S R → ∀ {c : ℝ}, 0 < c → c < 1 → ENNReal.ofReal c • P ≤ R →
    ∃ U, S U ∧ R = ENNReal.ofReal c • P + ENNReal.ofReal (1-c) • U

variable {S : Measure Ω → Prop}

theorem uniform_class (prob : ∀ R, S R → IsProbabilityMeasure R)
    (step : Removable P S) (hp : S P) {c : ℝ} (h0 : 0 < c) (h1 : c < 1)
    (hdom : ∀ R, S R → ENNReal.ofReal c • P ≤ R)
    (hq : S Q) : Q = P := by
  have : IsProbabilityMeasure P := prob _ hp
  have : IsProbabilityMeasure Q := prob _ hq
  symm
  apply Measure.eq_of_le_of_measure_univ_eq _ (by simp)
  apply Measure.le_iff.mpr
  intro s _
  suffices H : P.real s ≤ Q.real s from
    (ENNReal.toReal_le_toReal (measure_ne_top P s) (measure_ne_top Q s)).mp H
  have hb := sub_pos.mpr h1
  have bound (k : ℕ) : ∀ R, S R → (1-(1-c)^k) * P.real s ≤ R.real s := by
    induction k with
    | zero =>
      intro R _
      simp
    | succ k ih =>
      intro R hr
      obtain ⟨U,hu,he⟩ := step R hr h0 h1 (hdom R hr)
      have : IsProbabilityMeasure U := prob _ hu
      have finite (x : ℝ) (M : Measure Ω) [IsProbabilityMeasure M] :
          (ENNReal.ofReal x • M) s ≠ ∞ := by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top M s)
      rw [he, measureReal_add_apply (finite c P) (finite (1-c) U)]
      have hs (x : ℝ) (hx : 0 ≤ x) (M : Measure Ω) :
          (ENNReal.ofReal x • M).real s = x * M.real s := by
        rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hx, measureReal_def]
      rw [hs c h0.le, hs (1-c) hb.le, pow_succ]
      linarith only [mul_le_mul_of_nonneg_left (ih U hu) hb.le]
  have ht : Tendsto (fun k : ℕ => (1-(1-c)^k) * P.real s) atTop (𝓝 (P.real s)) := by
    have ht' := tendsto_pow_atTop_nhds_zero_of_lt_one hb.le (show 1-c<1 by linarith)
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub ht').mul_const (P.real s)
  exact le_of_tendsto ht (Eventually.of_forall fun k => bound k Q hq)

/-- Lemma 6.5 in abstract form. The two structural inputs are the backward
shift closure of the test equations and the mixing limit for submeasures
dominated by P. The common mass is never assumed for unrelated rivals. -/
theorem common_class (prob : ∀ R, S R → IsProbabilityMeasure R)
    (step : Removable P S) (hp : S P)
    (forward back : ℕ → Ω → Ω)
    (mf : ∀ n, Measurable (forward n)) (mb : ∀ n, Measurable (back n))
    (inv : ∀ n, Function.RightInverse (back n) (forward n))
    (shift : ∀ R, S R → ∀ n, S (R.map (back n)))
    (mix : ∀ ν : Measure Ω, ν ≤ P → ∀ s, MeasurableSet s →
      Tendsto (fun n => ν.real (forward n ⁻¹' s)) atTop (𝓝 (ν.real univ * P.real s)))
    (μ : Measure Ω) (mass : 0 < μ.real univ)
    (common : ∀ R, S R → μ ≤ R) (hq : S Q) : Q = P := by
  have : IsProbabilityMeasure P := prob _ hp
  let c := min (μ.real univ) (1/2)
  have h0 : 0 < c := lt_min mass (by norm_num)
  have h1 : c < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine uniform_class prob step hp h0 h1 ?_ hq
  intro R hr
  have : IsProbabilityMeasure R := prob _ hr
  refine Measure.le_iff.mpr ?_
  intro s hs
  have hh : μ.real univ * P.real s ≤ R.real s := by
    apply le_of_tendsto (mix μ (common P hp) s hs)
    refine Eventually.of_forall fun n => ?_
    have hn := (common _ (shift R hr n)) (forward n ⁻¹' s)
    rw [Measure.map_apply (mb n) (hs.preimage (mf n))] at hn
    have he : back n ⁻¹' (forward n ⁻¹' s) = s := by
      ext x
      simp only [Set.mem_preimage, inv n x]
    rw [he] at hn
    exact ENNReal.toReal_mono (measure_ne_top R s) hn
  rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top P s),
    ← ENNReal.ofReal_mul h0.le, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top R s)]
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) measureReal_nonneg).trans hh

end Mimics

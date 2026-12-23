module

public import Mimics.FiniteAverage

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Mimics.Averaging
open Endpoint Pattern
set_option maxHeartbeats 1300000
variable {a B p r : ℝ} {ha : 0 < a} {P Q : Measure Counts} {f : Counts → ℝ}
variable {D : ℕ → Measure Counts} [∀ i, IsFiniteMeasure (D i)]

def Ceiling (D : ℕ → Measure Counts) (Q : Measure Counts) :=
  ∀ f, UnitTest f → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (∫ x, f x ∂D n) ≤ (∫ x, f x ∂Q)+ε

omit [∀ i, IsFiniteMeasure (D i)] in
theorem rotated (hc : ∀ T, FixedClass ha B T → Ceiling D T)
    (hq : FixedClass ha B Q) (h : UnitTest f) : Covers D (∫ x, f x ∂Q) f := by
  intro k ε he
  have hu := hc _ (fixed_shift hq (-k)) _ (h.rot k) ε he
  rw [integral_map (show Measurable (shift (-k)) from (translateIndices _).measurable).aemeasurable
    (h.rot k).cont.aestronglyMeasurable] at hu
  have hh (x : Counts) : shift k (shift (-k) x) = x := by funext i; simp [shift]
  simpa only [hh] using hu

theorem quadratic (g : Counts → ℝ) (hg : UnitTest g) (h : p ∈ Icc (0:ℝ) 1)
    (d : ℝ) (μ : Measure Counts) [IsFiniteMeasure μ] :
    2*d*(p*μ.real univ - (∫ x, g x ∂μ)) - d^2 * μ.real univ ≤ ∫ x, (g x-p)^2 ∂μ := by
  have he : Integrable (fun x => p - g x) μ := (integrable_const p).sub (hg.int μ)
  have hb := integral_mono ((he.const_mul (2*d)).sub' (integrable_const (d^2)))
    ((hg.variance h).int μ) (fun x => by
      change 2*d*(p-g x) - d^2 ≤ (g x-p)^2
      nlinarith [sq_nonneg (g x-p+d)])
  rw [integral_sub (he.const_mul (2*d)) (integrable_const _),integral_const_mul,
    integral_sub (integrable_const p) (hg.int μ),integral_const,integral_const,
    smul_eq_mul,smul_eq_mul] at hb
  linarith

/-- Fix the finite number of shifts before choosing a large window. No
weak limit of the finite measures D n occurs in the argument. -/
theorem dominate_test (hp : Sampled a P) (hc : ∀ T, FixedClass ha B T → Ceiling D T)
    (hP : FixedClass ha B P) (hq : FixedClass ha B Q)
    (hm : ∀ᶠ n in atTop, r ≤ (D n).real univ ∧ (D n).real univ ≤ 1)
    (h : UnitTest f) : r * (∫ x, f x ∂P) ≤ ∫ x, f x ∂Q := by
  let _ := hp.1
  by_contra! he
  let p := ∫ x, f x ∂P
  let q := ∫ x, f x ∂Q
  let d := r*p-q
  have hd : 0 < d := sub_pos.mpr he
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (show 0 < d^2/4 by positivity))).exists
  obtain ⟨g,hg,ht,_,hv⟩ := finite_mean ha hp h (rotated hc hq h) (p:=p) rfl k
  have hu : ∀ᶠ n in atTop, (∫ x, g x ∂D n) ≤ q+d/8 := by
    have hh (x : Counts) : shift 0 x = x := by funext i; simp [shift]
    simpa only [hh] using ht 0 (d/8) (by positivity)
  have hp' : p ∈ Icc (0:ℝ) 1 := h.mean P
  obtain ⟨n,⟨hm1,hm2⟩,h1,h2⟩ :=
    (hm.and (hu.and (hc P hP _ (hg.variance hp') (d^2/4) (by positivity)))).exists
  have low : d-d/8 ≤ p*(D n).real univ - (∫ x, g x ∂D n) := by
    have := mul_le_mul_of_nonneg_left hm1 hp'.1
    change p*r ≤ p*(D n).real univ at this
    have eq : d = r*p-q := rfl
    linarith
  have qd := quadratic g hg hp' d (D n)
  change (3/4:ℝ)^k < d^2/4 at hk
  linarith [mul_le_mul_of_nonneg_left low (show 0 ≤ 2*d by positivity),
    mul_le_mul_of_nonneg_left hm2 (sq_nonneg d),sq_pos_of_pos hd]

theorem finite_unique (hp : Sampled a P) (hP : FixedClass ha B P)
    (hc : ∀ T, FixedClass ha B T → Ceiling D T) (hr : 0 < r)
    (hm : ∀ᶠ n in atTop, r ≤ (D n).real univ ∧ (D n).real univ ≤ 1) :
    UniqueZero ha B P := by
  let _ := hp.1
  let c := min r (1/2)
  have h0 : 0 < c := lt_min hr (by norm_num)
  have h1 : c < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  intro Q hq
  refine uniform_class (fun _ h => h.1) (fixed_removable hP) hP h0 h1 ?_ hq
  intro T hT
  let _ := hT.1
  have hs : IsFiniteMeasure (ENNReal.ofReal c • P) := ⟨by simp [smul_apply,smul_eq_mul]⟩
  apply continuous_domination
  intro f hf hn hl
  rw [integral_smul_measure, ENNReal.toReal_ofReal h0.le,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (integral_nonneg hn)).trans
    (dominate_test hp hc hP hT hm ⟨hf,hn,hl⟩)

end Mimics.Averaging

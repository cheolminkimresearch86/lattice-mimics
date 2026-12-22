module

public import Mimics.Moments
public import Work2.GeneralOccurrence
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
/-! Arbitrary products of unit boxes, with coincidences among boxes permitted.
The count of injective tuples is bounded before averaging.
The tensor factorization extends W17 FactorialExpectation to unequal functions. -/
noncomputable section
open MeasureTheory Set Work2.Model
open scoped ENNReal
namespace Mimics
variable {X : Measure Config} {r : ℕ} {B : ℝ}

theorem tensor_mass {I : Type*} (n : ℕ) (w : Fin n → I → ℝ≥0∞) :
    (∑' s : Fin n → I, ∏ i, w i (s i)) = ∏ i, ∑' j, w i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).tsum_eq, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [ih (fun i => w i.succ)]

def boxCount (C : Config) (u : Fin r → ℝ) : ℝ≥0∞ :=
  ∑' l : Fin r ↪ C.Label, ∏ i, (Icc (u i) (u i+1)).indicator (fun _ => (1:ℝ≥0∞)) (l i).1

theorem boxCount_measurable (u : Fin r → ℝ) : Measurable (fun C => boxCount C u) := by
  let v (x : Coordinates r) := ∏ i, (Icc (u i) (u i+1)).indicator (fun _ => (1:ℝ≥0∞)) (x i)
  have hv : Measurable v :=
    Finset.measurable_prod _ fun i _ =>
      (measurable_const.indicator measurableSet_Icc).comp (measurable_pi_apply i)
  exact Config.measurable_injective_sum id measurable_id hv

theorem boxCount_le (C : Config) (u : Fin r → ℝ) :
    boxCount C u ≤ ∏ i, C.count (Icc (u i) (u i+1)) := by
  let w (i : Fin r) (l : C.Label) :=
    (Icc (u i) (u i+1)).indicator (fun _ => (1:ℝ≥0∞)) l.1
  calc
    _ ≤ ∑' s : Fin r → C.Label, ∏ i, w i (s i) :=
      tsum_comp_le_tsum_of_injective DFunLike.coe_injective (fun s : Fin r → C.Label =>
        ∏ i, w i (s i))
    _ = _ := by rw [tensor_mass]; simp only [w, Config.count_eq_labelSum]

theorem product_holder (hr : 0 < r) (X : Measure Config) (u : Fin r → ℝ) :
    (∫⁻ C, ∏ i, C.count (Icc (u i) (u i+1)) ∂X) ≤
      ∏ i, (∫⁻ C, C.count (Icc (u i) (u i+1)) ^ r ∂X) ^ ((r:ℝ)⁻¹) := by
  have hp : ∑ _ : Fin r, (r:ℝ)⁻¹ = 1 := by simp [hr.ne']
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := X) Finset.univ
    (f := fun i C => C.count (Icc (u i) (u i+1)) ^ r)
    (fun i _ => ((Config.measurable_count measurableSet_Icc).pow_const r).aemeasurable)
    hp (fun i _ => by positivity)
  simpa only [ENNReal.pow_rpow_inv_natCast hr.ne'] using h

theorem product_uniform [IsProbabilityMeasure X] (hr : 0 < r) (h : AtOrder B X r)
    (g : Envelope B 1) (u : Fin r → ℝ) :
    (∫⁻ C, ∏ i, C.count (Icc (u i) (u i+1)) ∂X) ≤ ENNReal.ofReal (momentCap g r) := by
  refine (product_holder hr X u).trans ?_
  calc
    _ ≤ ∏ _ : Fin r, (ENNReal.ofReal (momentCap g r)) ^ ((r:ℝ)⁻¹) := by
      exact Finset.prod_le_prod fun i _ =>
        ENNReal.rpow_le_rpow (moment_lintegral hr h g (u i) (u i+1) (by linarith)) (by positivity)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                    ENNReal.rpow_inv_natCast_pow hr.ne']

theorem box_uniform [IsProbabilityMeasure X] (hr : 0 < r) (h : AtOrder B X r)
    (g : Envelope B 1) (u : Fin r → ℝ) :
    (∫⁻ C, boxCount C u ∂X) ≤ ENNReal.ofReal (momentCap g r) :=
  (lintegral_mono (fun C => boxCount_le C u)).trans (product_uniform hr h g u)

end Mimics

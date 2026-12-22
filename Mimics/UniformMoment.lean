module

public import Mimics.BesselSum
public import Mimics.Shift
public import Mimics.Decay

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
open scoped ENNReal

theorem uniform_moment {X : Measure Config} [IsProbabilityMeasure X]
    {r : ℕ} {B : ℝ} (hr : 0 < r) (h : AtOrder B X r) (g : Envelope B 1) :
    (∫⁻ C, (weightSum C)^r ∂X) ≤ ENNReal.ofReal weightMass ^ r * ENNReal.ofReal (momentCap g r) := by
  let a (j : ℤ) := ENNReal.ofReal (weight j)
  let N (j : ℤ) (C : Config) := C.count (Tail.cell j)
  let M := ENNReal.ofReal (momentCap g r)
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
    _ = _ := by
      rw [weightMass,ENNReal.ofReal_tsum_of_nonneg weight_nn weight_summable]


variable {X : Measure Config} [IsProbabilityMeasure X] {r : ℕ} {B : ℝ}

def cap (g : Envelope B 1) (n : ℕ) :=
  (ENNReal.ofReal weightMass ^ n * ENNReal.ofReal (momentCap g n)).toReal

def loadAt (r : ℕ) (t : ℝ) (C : Config) : ℝ := ((weightSum (move t C))^r).toReal

theorem load_nonneg (r : ℕ) (t : ℝ) (C : Config) : 0 ≤ loadAt r t C := ENNReal.toReal_nonneg

theorem load_meas (r : ℕ) (t : ℝ) : Measurable (loadAt r t) :=
  ((measurable_weightSum.comp (move t).measurable).pow_const r).ennreal_toReal

theorem move_prob (X : Measure Config) [IsProbabilityMeasure X] (t : ℝ) :
    IsProbabilityMeasure (X.map (move t)) :=
  (Measure.isProbabilityMeasure_map_iff (move t).measurable.aemeasurable).mpr inferInstance

theorem moved_moment (hr : 0 < r) (h : AtOrder B X r) (g : Envelope B 1) (t : ℝ) :
    (∫⁻ C, weightSum (move t C)^r ∂X) ≤
     ENNReal.ofReal weightMass ^ r * ENNReal.ofReal (momentCap g r) := by
  let _ := move_prob X t
  have ht := uniform_moment hr (order_move h t) g
  rw [lintegral_map (measurable_weightSum.pow_const r) (move t).measurable] at ht
  exact ht

theorem square_moment (hr : 0 < r) (h : AtOrder B X (r+r)) (g : Envelope B 1) (t : ℝ) :
    MemLp (loadAt r t) 2 X ∧ (∫ C, ‖loadAt r t C‖^2 ∂X) ≤ cap g (r+r) := by
  have hu := moved_moment (by omega : 0 < r+r) h g t
  have hf : ENNReal.ofReal weightMass ^ (r+r) * ENNReal.ofReal (momentCap g (r+r)) ≠ ∞ := by
    finiteness
  have he (C) : ‖loadAt r t C‖^2 = (weightSum (move t C)^(r+r)).toReal := by
    rw [Real.norm_of_nonneg (load_nonneg _ _ _),loadAt,pow_add,ENNReal.toReal_mul,sq]
  have hm : Measurable (fun C => weightSum (move t C)^(r+r)) := (measurable_weightSum.comp (move t).measurable).pow_const (r+r)
  rw [memLp_two_iff_integrable_sq_norm (load_meas _ _).aestronglyMeasurable]
  simp_rw [he]
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable (ne_top_of_le_ne_top hf hu),?_⟩
  rw [integral_toReal hm.aemeasurable
    (ae_lt_top hm (ne_top_of_le_ne_top hf hu))]
  exact ENNReal.toReal_mono hf hu

end Mimics.Alignment

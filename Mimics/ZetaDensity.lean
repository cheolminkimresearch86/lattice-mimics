module

public import Mimics.ArcsineBound
public import Mimics.SignedPotential

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

def zetaD (R : ℝ) (h : ℝ → ℝ) (z : ℝ) :=
  (rays R).indicator (correction R h) z - (Set.Ioo (-R) R).indicator h z

theorem zeta_in (hx : |x| < R) (h : ℝ → ℝ) : zetaD R h x = -h x := by
  have hx1 : x ∉ rays R := not_lt.mpr hx.le
  rw [zetaD,Set.indicator_of_notMem hx1,Set.indicator_of_mem (show x ∈ Set.Ioo (-R) R from
    abs_lt.mp hx),zero_sub]

theorem zeta_out (hx : R < |x|) (h : ℝ → ℝ) : zetaD R h x = correction R h x := by
  have hx1 : x ∉ Set.Ioo (-R) R := fun h1 => (abs_lt.mpr h1).not_gt hx
  rw [zetaD,Set.indicator_of_mem (show x ∈ rays R from hx),Set.indicator_of_notMem hx1,sub_zero]

theorem zeta_mass (hb : BddData R A h) :
    Integrable (zetaD R h) ∧ (∫ z, zetaD R h z) = 0 := by
  have hc := correction_mass hb
  have h1 := IntegrableOn.integrable_indicator hc.1 (ray_meas R)
  have h2 := IntegrableOn.integrable_indicator (bounded_integrable hb) measurableSet_Ioo
  refine ⟨h1.sub h2,?_⟩
  unfold zetaD
  rw [integral_sub h1 h2,integral_indicator (ray_meas R),integral_indicator measurableSet_Ioo,
    hc.2,sub_self]

theorem zeta_tv (hr : 0 < R) (hb : BddData R A h) :
    (∫ z, |zetaD R h z|) ≤ 4*R*A := by
  have h1 := IntegrableOn.integrable_indicator (correction_mass hb).1.abs (ray_meas R)
  have h2 := IntegrableOn.integrable_indicator (bounded_integrable hb).abs measurableSet_Ioo
  apply (integral_mono (zeta_mass hb).1.abs (h1.add h2) ?_).trans
  · rw [integral_add' h1 h2,integral_indicator (ray_meas R),integral_indicator measurableSet_Ioo]
    exact correction_l1 hr hb
  · intro z
    simp only [Pi.add_apply,zetaD]
    apply (abs_sub _ _).trans
    simp [Set.indicator,apply_ite (abs : ℝ → ℝ)]

theorem zeta_log (hb : BddData R A h) (hx : |x| ≠ R) :
    Integrable (fun z => zetaD R h z * log |x-z|) ∧
    (∫ z, zetaD R h z * log |x-z|) = potential R h x := by
  have hi := potential_int hb hx
  have h1 := IntegrableOn.integrable_indicator hi.1 (ray_meas R)
  have h2 := IntegrableOn.integrable_indicator hi.2.1 measurableSet_Ioo
  have he : (fun z => zetaD R h z * log |x-z|) =
      (rays R).indicator (fun z => correction R h z * log |x-z|) -
      (Set.Ioo (-R) R).indicator (fun z => h z * log |x-z|) := by
    funext z
    simp only [Pi.sub_apply,zetaD,sub_mul,Set.indicator_mul_left]
  rw [he]
  refine ⟨h1.sub h2,?_⟩
  rw [integral_sub' h1 h2,integral_indicator (ray_meas R),integral_indicator measurableSet_Ioo]
  rfl

theorem zeta_bound (hr : 0 < R) (ha : 0 ≤ A) (hb : BddData R A h) (hz : R < |z|) :
    |zetaD R h z| ≤ 2*A*√(R/(|z|-R)) ∧
      (2*R ≤ |z| → |zetaD R h z| ≤ 8*A*R^2/(π*|z|^2)) := by
  rw [zeta_out hz]
  refine ⟨(tip_bound hr ha hb hz).trans ?_,exterior_bound hr ha hb⟩
  have ht := sub_pos.mpr hz
  have hp := root_ext hr hz
  rw [sqrt_div hr.le,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt ht.le,sq_sqrt hr.le,sq_sqrt hp.le]
  have hd : R*(|z|-R) ≤ z^2-R^2 := by nlinarith [sq_abs z]
  nlinarith [mul_le_mul_of_nonneg_left hd hr.le]

end Mimics.Endpoint

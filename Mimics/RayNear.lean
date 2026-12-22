module

public import Mimics.RayMultiplier

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

theorem inv_sqrt_area (hp : 0 ≤ p) :
    IntervalIntegrable (fun u => 1/√u) volume 0 p ∧
    (∫ u in (0:ℝ)..p, 1/√u) = 2*√p := by
  have hc : ContinuousOn (fun u => 2*√u) (Set.Icc (0:ℝ) p) := by fun_prop
  have hd : ∀ u ∈ Set.Ioo (0:ℝ) p, HasDerivAt (fun u => 2*√u) (1/√u) u := by
    intro u hu
    convert (((hasDerivAt_id' u).sqrt hu.1.ne').const_mul 2) using 1
    ring
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg hc hd (fun _ _ => by positivity))
  exact ⟨hi,by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp hc hd hi,
    sqrt_zero,mul_zero,sub_zero]⟩

theorem ray_scaled_int (_hr : 0 < R) (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hi : IntervalIntegrable f volume p q) :
    IntervalIntegrable (scaledRay R t f) volume p q := by
  have hc : ContinuousOn (fun u => √u/(u+t)*rightFactor R t u) (Set.uIcc p q) := by
    have hh : ∀ x ∈ Set.uIcc p q, x+t ≠ 0 := fun x hx =>
      (add_pos_of_nonneg_of_pos ((le_min hp hq).trans hx.1) ht).ne'
    unfold rightFactor;fun_prop
  apply (hi.continuousOn_mul hc).congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_uIoc (a:=p) (b:=q))] with u hu
  have h0 : 0 < u := (le_min hp hq).trans_lt hu.1
  dsimp only [scaledRay,rayWeight,leftFactor,weightedFn]
  field_simp
  rw [sq_sqrt h0.le]

theorem ray_near (hr : 0 < R) (ht : 0 < t) (_ha : 0 ≤ A)
    (hi : IntervalIntegrable f volume 0 1) (hf : ∀ u, |f u| ≤ A) :
    |∫ u in (0:ℝ)..1, scaledRay R t f u| ≤ 2*A := by
  have hu := inv_sqrt_area zero_le_one
  have hv := ray_scaled_int hr ht le_rfl zero_le_one hi
  rw [←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
  apply (intervalIntegral.integral_mono_on zero_le_one hv.norm (hu.1.const_mul A) ?_).trans_eq
  · rw [intervalIntegral.integral_const_mul,hu.2,sqrt_one]; ring
  intro u huv
  have hh := weight_unit hr ht huv.1
  simp only [Real.norm_eq_abs,scaledRay,weightedFn,abs_mul,abs_div,abs_of_nonneg hh.1,
    abs_of_nonneg (sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (by positivity) hh.2).trans
    ((div_le_div_of_nonneg_right (hf u) (sqrt_nonneg _)).trans_eq (by ring))

end Mimics.Endpoint

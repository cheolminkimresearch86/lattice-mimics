module

public import Mimics.GainPrimitive

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

theorem green_piece (hx : |x| < R) (hab : a ≤ b) (ha : -R ≤ a) (hb : b ≤ R)
    (hn : x ≤ a ∨ b ≤ x) :
    IntervalIntegrable (gain R x) volume a b ∧
      (∫ y in a..b, gain R x y) = greenPrimitive R x b - greenPrimitive R x a := by
  have hd : ∀ y ∈ Set.Ioo a b, HasDerivAt (greenPrimitive R x) (gain R x y) y := by
    intro y hy
    exact green_deriv hx (abs_lt.mpr ⟨ha.trans_lt hy.1,hy.2.trans_le hb⟩)
      (by rcases hn with h|h
          · exact (h.trans_lt hy.1).ne
          · exact (hy.2.trans_le h).ne')
  have hc := (green_continuous hx).continuousOn (s:=Set.Icc a b)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg hc hd
      (fun y _ => gain_nonneg ((abs_nonneg x).trans hx.le) x y))
  exact ⟨hi,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi⟩

theorem constant_surplus (hx : |x| < R) :
    IntervalIntegrable (gain R x) volume (-R) R ∧
    (∫ y in -R..R, gain R x y) = π*√(R^2-x^2) := by
  have hr := (abs_nonneg x).trans_lt hx
  obtain ⟨ha,hb⟩ := abs_lt.mp hx
  have hl := green_piece hx ha.le le_rfl hb.le (Or.inr le_rfl)
  have hu := green_piece hx hb.le ha.le le_rfl (Or.inl le_rfl)
  refine ⟨hl.1.trans hu.1,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals hl.1 hu.1, hl.2,hu.2,sub_add_sub_cancel',
    greenPrimitive,greenPrimitive,neg_div,div_self hr.ne',arcsin_one,arcsin_neg_one]
  simp only [gain,neg_sq,sub_self,mul_zero,sqrt_zero,zero_div,arsinh_zero]
  ring

theorem gain_bounded_difference (hv : 0 ≤ t) :
    2*t-log (cosh t ^ 2) = 2 * log (2/(1+exp (-2*t))) ∧
    2 * log (2/(1+exp (-2*t))) ∈ Set.Ico (0:ℝ) (2*log 2) := by
  have he := exp_pos (-2*t)
  have hh : exp (-2*t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  constructor
  · rw [log_pow,Nat.cast_ofNat,←mul_sub]
    congr 1
    apply Real.exp_injective
    rw [exp_sub,exp_log (cosh_pos t),exp_log (by positivity),
      cosh_eq,show -2*t= -(t+t) by ring,exp_neg,exp_neg,exp_add]
    have hp := exp_pos t
    field_simp
  · exact ⟨mul_nonneg (by norm_num) (log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))),
      mul_lt_mul_of_pos_left (log_lt_log (by positivity)
        ((div_lt_iff₀ (by positivity)).mpr (by linarith))) (by norm_num)⟩

theorem strict_price (hx : |x| < R) (hu : 0 ≤ u) :
    2*u/π * (∫ y in -R..R, gain R x y) - log (cosh (u*√(R^2-x^2)) ^ 2) =
      2 * log (2/(1+exp (-2*(u*√(R^2-x^2))))) ∧
    2 * log (2/(1+exp (-2*(u*√(R^2-x^2))))) ∈ Set.Ico (0:ℝ) (2*log 2) := by
  rw [(constant_surplus hx).2,show 2*u/π * (π*√(R^2-x^2)) = 2*(u*√(R^2-x^2)) by
    have hp := pi_pos
    field_simp]
  exact gain_bounded_difference (by positivity)

end Mimics.Endpoint

module

public import Mimics.Balayage

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

def halfAxis := {s : ℝ | 0 < s ∧ s^2-1 ≠ 0}
def cMap (R s : ℝ) := R*(s^2+1)/(s^2-1)
def cSpeed (R s : ℝ) := -(4*R*s)/(s^2-1)^2
def coord (R y : ℝ) := √((R+y)/(R-y))

theorem halfAxis_meas : MeasurableSet halfAxis :=
  by unfold halfAxis; measurability

theorem cMap_meas (R : ℝ) : Measurable (cMap R) := by unfold cMap;fun_prop

theorem cMap_deriv (hs : s ∈ halfAxis) (R : ℝ) :
    HasDerivWithinAt (cMap R) (cSpeed R s) halfAxis s := by
  have h := (hasDerivAt_id' s).pow 2
  convert (((h.add_const 1).const_mul R).div (h.sub_const 1) hs.2).hasDerivWithinAt using 1
  · rfl
  · unfold cSpeed; simp only [Pi.pow_apply];ring

theorem cMap_inj (hr : 0 < R) : Set.InjOn (cMap R) halfAxis := by
  intro s hs t ht he
  rw [cMap,cMap,div_eq_div_iff hs.2 ht.2] at he
  have h : s^2=t^2 := by
    apply mul_left_cancel₀ hr.ne'
    linarith
  nlinarith [hs.1,ht.1]

theorem cMap_exact (hr : 0 < R) : cMap R '' halfAxis = rays R := by
  ext z
  constructor
  · rintro ⟨s,hs,rfl⟩
    have h0 := hs.1
    have hu := hs.2
    have he : cMap R s ^ 2 - R^2 = (2*R*s)^2/(s^2-1)^2 := by
      unfold cMap;field_simp;ring
    have hh : 0 < cMap R s ^ 2 - R^2 := he.symm ▸ (by positivity)
    change R < |cMap R s|
    nlinarith [sq_abs (cMap R s),abs_nonneg (cMap R s)]
  · intro hz
    have hz1 : R < |z| := hz
    have h0 : 0 < (z+R)/(z-R) := by
      rcases lt_abs.mp hz1 with h|h
      · exact div_pos (by linarith) (by linarith)
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    have hd : z-R ≠ 0 := by rcases lt_abs.mp hz1 with h|h <;> linarith
    have hu : (z+R)/(z-R)-1 ≠ 0 := by
      rw [sub_ne_zero,ne_eq,div_eq_iff hd];linarith
    refine ⟨√((z+R)/(z-R)),⟨sqrt_pos.2 h0,by rw [sq_sqrt h0.le];exact hu⟩,?_⟩
    rw [cMap,sq_sqrt h0.le,div_eq_iff hu];field_simp;ring

theorem coord_pos (hy : |y| < R) : 0 < coord R y := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hy
  exact sqrt_pos.2 (div_pos (by linarith) (by linarith))

theorem coord_sq (hy : |y| < R) : coord R y ^ 2 = (R+y)/(R-y) := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hy
  exact sq_sqrt (div_nonneg (by linarith) (by linarith))

theorem coord_rad (hy : |y| < R) : √(R^2-y^2) = coord R y * (R-y) := by
  have h := sub_pos.mpr (abs_lt.mp hy).2
  have hp := coord_pos hy
  rw [←sqrt_sq (show 0 ≤ coord R y * (R-y) by positivity),mul_pow,coord_sq hy]
  congr 1
  field_simp;ring

end Mimics.Endpoint

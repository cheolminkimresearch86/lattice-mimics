module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

def rays (R : ℝ) := {z | R < |z|}

def angles (R y : ℝ) := {t | t ∈ Set.Ioo (0:ℝ) π ∧ y-R*cos t ≠ 0}

def outside (R y t : ℝ) := (R^2-R*y*cos t)/(y-R*cos t)

def back (R y z : ℝ) := (y*z-R^2)/(R*(z-y))

theorem angle_meas (R y : ℝ) : MeasurableSet (angles R y) :=
  measurableSet_Ioo.inter (measurableSet_eq_fun (by fun_prop) measurable_const).compl

theorem ray_meas (R : ℝ) : MeasurableSet (rays R) :=
  measurableSet_lt measurable_const (by fun_prop)

theorem disk_pos (hy : |y| < R) : 0 < R^2-y^2 := by
  rw [←sq_abs y]
  nlinarith [abs_nonneg y]

theorem outside_sq (ht : t ∈ angles R y) :
    outside R y t ^ 2 - R^2 =
      R^2*(R^2-y^2)*sin t ^ 2 / (y-R*cos t)^2 := by
  rw [show sin t ^ 2 = 1 - cos t ^ 2 by linarith [sin_sq_add_cos_sq t]]
  have hn := ht.2
  unfold outside
  field_simp;ring

theorem jump_ray (ht : t ∈ angles R y) :
    outside R y t - y = (R^2-y^2)/(y-R*cos t) := by
  have hn := ht.2
  unfold outside;field_simp;ring

theorem outside_mem (hy : |y| < R) (ht : t ∈ angles R y) : outside R y t ∈ rays R := by
  have hr := (abs_nonneg y).trans_lt hy
  have h := disk_pos hy
  have h1 := sin_pos_of_pos_of_lt_pi ht.1.1 ht.1.2
  have h2 := ht.2
  have hp : 0 < outside R y t ^ 2 - R^2 := by rw [outside_sq ht];positivity
  change R < |outside R y t|
  by_contra! he
  nlinarith [abs_nonneg (outside R y t), sq_abs (outside R y t)]

theorem back_left (hy : |y| < R) (ht : t ∈ angles R y) : back R y (outside R y t) = cos t := by
  have hr := (abs_nonneg y).trans_lt hy
  have hd := disk_pos hy
  have he := ht.2
  rw [back,jump_ray ht,outside]
  field_simp;ring

theorem outside_inj (hy : |y| < R) : Set.InjOn (outside R y) (angles R y) := by
  intro s hs t ht he
  have h := (back_left hy hs).symm.trans ((congrArg (back R y) he).trans (back_left hy ht))
  rw [←arccos_cos hs.1.1.le hs.1.2.le,h,arccos_cos ht.1.1.le ht.1.2.le]

theorem ray_diff (hy : |y| < R) (hz : z ∈ rays R) : z-y ≠ 0 :=
  sub_ne_zero.mpr fun e => hy.not_ge (e ▸ (show R ≤ |z| from hz.le))

theorem back_bound (hy : |y| < R) (hz : z ∈ rays R) : |back R y z| < 1 := by
  have hr := (abs_nonneg y).trans_lt hy
  have h := ray_diff hy hz
  have he : 0 < z^2-R^2 := by
    change R < |z| at hz
    rw [←sq_abs z];nlinarith
  have hp : 0 < 1 - back R y z ^ 2 := by
    rw [show 1 - back R y z ^ 2 = (R^2-y^2)*(z^2-R^2)/(R*(z-y))^2 by
      unfold back;field_simp;ring]
    have := disk_pos hy
    positivity
  nlinarith [sq_abs (back R y z),abs_nonneg (back R y z)]

theorem back_right (hy : |y| < R) (hz : z ∈ rays R) :
    arccos (back R y z) ∈ angles R y ∧ outside R y (arccos (back R y z)) = z := by
  have hr := (abs_nonneg y).trans_lt hy
  have hd := disk_pos hy
  have h := ray_diff hy hz
  obtain ⟨h1,h2⟩ := abs_lt.mp (back_bound hy hz)
  have hh := cos_arccos h1.le h2.le
  have hx : y-R*cos (arccos (back R y z)) ≠ 0 := by
    rw [hh,show y-R*back R y z = (R^2-y^2)/(z-y) by rw [back];field_simp;ring]
    exact div_ne_zero hd.ne' h
  refine ⟨⟨⟨arccos_pos.mpr h2,arccos_lt_pi.mpr h1⟩,hx⟩,?_⟩
  rw [outside,div_eq_iff hx,hh,back];field_simp;ring

theorem rays_exact (hy : |y| < R) : outside R y '' angles R y = rays R := by
  ext z
  exact ⟨fun ⟨t,ht,he⟩ => he ▸ outside_mem hy ht,
    fun hz => ⟨_,(back_right hy hz).1,(back_right hy hz).2⟩⟩

end Mimics.Endpoint

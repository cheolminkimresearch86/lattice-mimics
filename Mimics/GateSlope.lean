module

public import Mimics.HitTotal
public import Mimics.QuadCircle

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t s n D : ℕ} {γ : ℝ}


open Labels
def point (M L : ℕ) (i : Fin M) := (L:ℝ)/M*i.val
def field (L : ℕ) (T : Finset (Fin M)) (x : ℝ) :=
  ∏ i ∈ T, (harmonic L 1 x - node i)
def slope (L : ℕ) (T : Finset (Fin M)) (i : Fin M) :=
  ‖deriv (field L T) (point M L i)‖ ^ 2

theorem chord (i j : Fin M) :
    ‖node i - node j‖ = 2 * |sin (angle M ((i.val:ℝ)-j.val))| := by
  have h : node i - node j =
      (wave (2 * angle M ((i.val:ℝ)-j.val))-1) * node j := by
    rw [sub_mul,node,node,← wave_add,one_mul]
    congr 2
    unfold angle
    ring
  rw [h,wave_diff,norm_mul,node,wave_norm,mul_one,norm_mul,norm_mul,wave_norm,one_mul,
    norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  norm_num

theorem eval_gate {x : Fin t → Fin M} (hx : Function.Injective x) (hL : 0 < L) (j : Fin M) :
    field L (sitesOf x) (point M L j) = gate x j := by
  simp only [field,point,harmonic_grid hL,sitesOf,prod_image hx.injOn,gate]
  rw [show mode 1 j = node j by simpa using mode_nat j 1]

def frequencyFactor (L : ℕ) := (↑(2*π/L:ℝ) : ℂ) * Complex.I

theorem first_deriv (L : ℕ) (u : ℝ) :
    HasDerivAt (harmonic L 1) (harmonic L 1 u * frequencyFactor L) u := by
  have he : harmonic L 1 = fun x : ℝ => Complex.exp (frequencyFactor L*x) := by
    funext x
    unfold harmonic wave angle frequencyFactor
    push_cast
    congr 1
    ring
  rw [he]
  apply (Complex.hasDerivAt_exp _).comp u
  simpa only [mul_one] using! ((hasDerivAt_id (u : ℂ)).const_mul (frequencyFactor L)).comp_ofReal

theorem slope_formula (hL : 0 < L) {T : Finset (Fin M)} {y : Fin M} (hy : y ∈ T) :
    slope L T y = (2*π/L)^2 * ∏ i ∈ T.erase y, ‖node y - node i‖^2 := by
  let u := point M L y
  have he : harmonic L 1 u = node y := by
    unfold u
    rw [point,harmonic_grid hL]
    simpa using mode_nat y 1
  have hf : field L T = (fun x => harmonic L 1 x - node y) * field L (T.erase y) := by
    funext x
    exact (mul_prod_erase T (fun i => harmonic L 1 x - node i) hy).symm
  have hd : DifferentiableAt ℝ (field L (T.erase y)) u :=
    DifferentiableAt.fun_finsetProd (u:=T.erase y) (f:=fun i x => harmonic L 1 x - node i)
      (fun i _ => (first_deriv L u).differentiableAt.sub_const _)
  have hh := ((first_deriv L u).sub_const (node y)).mul hd.hasDerivAt
  rw [he,sub_self,zero_mul,add_zero] at hh
  change ‖deriv (field L T) u‖ ^ 2 = _
  rw [hf,hh.deriv,norm_mul,norm_mul,node,wave_norm,one_mul,frequencyFactor,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    field,he,norm_prod,mul_pow,← prod_pow]
  rfl

end Mimics.Quad

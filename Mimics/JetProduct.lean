module

public import Mimics.JetRow

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}

open scoped ComplexOrder
variable {n r : ℕ}

theorem eval_split {x : Fin t → Fin M} (hx : Function.Injective x)
    (y : Fin n → Fin M) (L : ℕ) (u : ℝ) :
    evalProd (Fin.append x y) (harmonic L 1 u) =
      field L (sitesOf x) u * evalProd y (harmonic L 1 u) := by
  simp only [evalProd,Fin.prod_univ_add,Fin.append_left,Fin.append_right,field,sitesOf,
    prod_image hx.injOn]

theorem eval_slope {x : Fin t → Fin M} (hx : Function.Injective x)
    (y : Fin n → Fin M) (hL : 0 < L) {j : Fin M} (hj : j ∈ sitesOf x) :
    HasDerivAt (fun u => evalProd (Fin.append x y) (harmonic L 1 u))
      (deriv (field L (sitesOf x)) (point M L j) * gate y j) (point M L j) := by
  let u := point M L j
  have hf : DifferentiableAt ℝ (field L (sitesOf x)) u :=
    DifferentiableAt.fun_finsetProd (u:=sitesOf x) (f:=fun i x => harmonic L 1 x - node i)
      (fun i _ => (first_deriv L u).differentiableAt.sub_const _)
  have hg : DifferentiableAt ℝ (fun v => evalProd y (harmonic L 1 v)) u :=
    DifferentiableAt.fun_finsetProd (u:=univ) (f:=fun i v => harmonic L 1 v - node (y i))
      (fun i _ => (first_deriv L u).differentiableAt.sub_const _)
  have hz : field L (sitesOf x) u = 0 := by
    rw [field,show harmonic L 1 u = node j from wave_at hL j]
    exact prod_eq_zero hj (sub_self _)
  have hd := hf.hasDerivAt.mul hg.hasDerivAt
  simp only [hz,zero_mul,add_zero,show harmonic L 1 u = node j from wave_at hL j] at hd
  simp only [eval_split hx]
  exact hd

theorem jet_last {x : Fin t → Fin M} (hx : Function.Injective x)
    (y : Fin n → Fin M) {j : Fin M} (hj : j ∈ sitesOf x) :
    (Matrix.of (pushRow (fourier M (t+n+1) ∘ Fin.append x y) (jet (t+n+1) j))).det =
      (↑(√(M:ℝ)) : ℂ)⁻¹^(t+n+1) * (altDet (Fin.append x y) *
        (deriv (field (t+n+1) (sitesOf x)) (point M (t+n+1) j) * gate y j)) := by
  have hd := diff_last (fourier M (t+n+1) ∘ Fin.append x y) (fieldRow M (t+n+1))
    (jet_hasDeriv (Nat.succ_pos (t+n)) j)
  simp only [field_last] at hd
  exact hd.unique (((eval_slope hx y (Nat.succ_pos (t+n)) hj).const_mul _).const_mul _)

theorem jet_atom {x : Fin t → Fin M} (hx : Function.Injective x)
    (y : Fin n → Fin M) {j : Fin M} (hj : j ∈ sitesOf x) :
    extra (fourier M (t+n+1)) (jet (t+n+1) j) (Fin.append x y) =
      slope (t+n+1) (sitesOf x) j * front (n+1) x * (source (base x) y * ‖gate y j‖^2) := by
  rw [extra,massG,square_vol,Nat.descFactorial_self,jet_last hx y hj,alt_split]
  simp only [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_prod,mul_pow,← prod_pow]
  rw [pow_right_comm,inv_pow,Real.sq_sqrt (by positivity)]
  unfold slope front source base
  simp only [div_eq_mul_inv,_root_.mul_inv_rev, inv_pow,Nat.add_assoc]
  ring

theorem jet_weight (hm : 0 < M) (hl : t+s ≤ M) (hs : 0 < s)
    (x : Fin t → Fin M) {j : Fin M} (hj : j ∈ sitesOf x) :
    slope (t+s) (sitesOf x) j * influence s x j =
      s * extra (fourier M (t+s)) (jet (t+s) j) x := by
  by_cases hx : Function.Injective x
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [← extra_rows (r:=n) (fourier_orthogonal hl hm) _ _ (by omega),influence,cofactor_last]
    have he (y : Fin n → Fin M) : extra (fourier M (t+n.succ)) (jet (t+n.succ) j)
        (Fin.append x y) = slope (t+n.succ) (sitesOf x) j * front n.succ x *
        (source (base x) y * ‖gate y j‖^2) := jet_atom hx y hj
    simp_rw [he]
    rw [←mul_sum]
    ring
  · have hz := not_ne_iff.mp (mt (alt_ne x).mp hx)
    simp [extra_repeat _ _ _ hx,influence,front,hz]

end Mimics.Quad

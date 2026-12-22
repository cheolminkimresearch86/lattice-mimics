module

public import Mimics.QuadNodes

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}


theorem alt_prod (x : Fin t → Fin M) :
    altDet x = ∏ i, ∏ j, if i < j then node (x j) - node (x i) else (1 : ℂ) := by
  rw [altDet,det_vandermonde]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter]
  have ee : (univ.filter fun j => i < j) = Ioi i := by ext; simp
  rw [ee]; rfl

theorem alt_split (x : Fin t → Fin M) (y : Fin s → Fin M) :
    altDet (Fin.append x y) = altDet x * altDet y * ∏ j, gate x (y j) := by
  have hl (i : Fin t) (j : Fin s) : Fin.castAdd s i < Fin.natAdd t j := by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have hc (i j : Fin t) : Fin.castAdd s i < Fin.castAdd s j ↔ i < j := Iff.rfl
  rw [alt_prod,Fin.prod_univ_add]
  simp_rw [Fin.prod_univ_add (a:=t) (b:=s),Fin.append_left,Fin.append_right,
    ite_eq_left (hl _ _), ite_eq_right (not_lt.mpr (hl _ _).le),hc,
    Fin.natAdd_lt_natAdd_iff,prod_const_one,one_mul,prod_mul_distrib]
  rw [alt_prod,alt_prod,prod_comm (f:=fun i j => node (y j) - node (x i))]
  unfold gate
  ring

def splice (M t s : ℕ) : ((Fin t → Fin M) × (Fin s → Fin M)) ≃ (Fin (t+s) → Fin M) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd s i),fun j => z (Fin.natAdd t j))
  left_inv := by intro p; simp
  right_inv := by
    intro z
    funext k
    refine Fin.addCases (m:=t) (n:=s) ?_ ?_ k
    · intro i; simp
    · intro j; simp

theorem split_sum {A : Type*} [AddCommMonoid A] (f : (Fin (t+s) → Fin M) → A) :
    ∑ z, f z = ∑ x : Fin t → Fin M, ∑ y : Fin s → Fin M, f (Fin.append x y) := by
  rw [← Equiv.sum_comp (splice M t s) f,Fintype.sum_prod_type]; rfl

theorem det_grid (z : Fin L → Fin M) :
    ( (fourier M L).submatrix z id ).det =
      (↑(√(M:ℝ)) : ℂ)⁻¹ ^ L * altDet z := by
  have hv : (fourier M L).submatrix z id =
      (↑(√(M:ℝ)) : ℂ)⁻¹ • vandermonde (node ∘ z) := by
    ext i k
    simp [Cycle.fourier,entry,node,wave_pow,div_eq_mul_inv,mul_comm]
  rw [hv,det_smul,Fintype.card_fin]; rfl

theorem ordered_alt (hm : 0 < M) (hl : L ≤ M) (z : Fin L → Fin M) :
    ordered (prob M L) z = ‖altDet z‖ ^ 2 / ((M:ℝ)^L * L.factorial) := by
  rw [full_density (fourier_orthogonal hl hm),det_grid,norm_mul,norm_pow,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,pow_right_comm,
    inv_pow,Real.sq_sqrt (by positivity)]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

def front (s : ℕ) (x : Fin t → Fin M) :=
  ‖altDet x‖ ^ 2 / ((M:ℝ)^(t+s) * (t+s).factorial)

def source (v : Fin M → ℝ) (y : Fin s → Fin M) := ‖altDet y‖ ^ 2 * ∏ i, v (y i)

def joint (v : (Fin t → Fin M) → Fin M → ℝ) (x : Fin t → Fin M) (y : Fin s → Fin M) :=
  front s x * source (v x) y

theorem split_density (hm : 0 < M) (hl : t+s ≤ M)
    (x : Fin t → Fin M) (y : Fin s → Fin M) :
    ordered (prob M (t+s)) (Fin.append x y) = joint base x y := by
  rw [ordered_alt hm hl,alt_split,norm_mul,norm_mul,norm_prod, mul_pow,mul_pow,← prod_pow]
  unfold joint front source base
  ring

end Mimics.Quad

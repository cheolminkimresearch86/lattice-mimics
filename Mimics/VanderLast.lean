module

public import Mimics.FreeLabel

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}

open scoped ComplexOrder
variable {n r : ℕ}

theorem square_vol (W : Fin L → Fin L → ℂ) :
    vol W = ‖(Matrix.of W).det‖^2 := by
  apply Complex.ofReal_injective
  rw [vol_cast,blockG,det_mul,det_conjTranspose]
  exact (Complex.mul_conj _).trans (by rw [Complex.normSq_eq_norm_sq])

theorem alt_perm (x : Fin n → Fin M) (e : Equiv.Perm (Fin n)) :
    ‖altDet (x ∘ e)‖^2 = ‖altDet x‖^2 := by
  let W : Fin n → Fin n → ℂ := fun i k => node (x i)^k.val
  have he : vol (W ∘ e) = vol W := by
    unfold vol
    rw [show blockG (W ∘ e) = (blockG W).submatrix e e from rfl,det_submatrix_equiv_self]
  rw [square_vol,square_vol] at he
  exact he

theorem source_perm (w : Fin M → ℝ) (x : Fin n → Fin M) (e : Equiv.Perm (Fin n)) :
    source w (x ∘ e) = source w x := by
  rw [source,source,alt_perm,← Equiv.prod_comp e (fun i => w (x i))]
  rfl

def evalProd (x : Fin n → Fin M) (z : ℂ) := ∏ i, (z - node (x i))

theorem vander_last (x : Fin n → Fin M) (z : ℂ) :
    (vandermonde (Fin.snoc (node ∘ x) z : Fin (n+1) → ℂ)).det =
      altDet x * evalProd x z := by
  let a : Fin (n+1) → ℂ := Fin.snoc (node ∘ x) z
  have hh : (vandermonde a).det =
      ∏ i, ∏ j, if i < j then a j - a i else (1:ℂ) := by
    rw [det_vandermonde]
    refine prod_congr rfl fun i _ => ?_
    rw [←prod_filter]
    congr 1
    ext; simp
  change (vandermonde a).det = _
  rw [hh,Fin.prod_univ_castSucc]
  simp only [Fin.prod_univ_castSucc (n:=n),a,Fin.snoc_last,Fin.snoc_castSucc,
    Fin.castSucc_lt_last,Fin.castSucc_lt_castSucc_iff,show ∀ i : Fin n, ¬Fin.last n < i.castSucc from fun i => not_lt.mpr (Fin.castSucc_lt_last i).le,lt_self_iff_false,
    ↓reduceIte,prod_const_one,mul_one,prod_mul_distrib,Function.comp_apply]
  rw [alt_prod,evalProd]

theorem alt_snoc (x : Fin n → Fin M) (j : Fin M) :
    altDet (Fin.snoc x j : Fin (n+1) → Fin M) = altDet x * gate x j := by
  rw [altDet,Fin.comp_snoc,vander_last]; rfl

end Mimics.Quad

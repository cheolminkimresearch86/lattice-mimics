module

public import Mimics.Perturbation

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}

open scoped ComplexOrder
variable {n r : ℕ}

def blockG (W : Fin t → Fin L → ℂ) := Matrix.of W * (Matrix.of W)ᴴ
def vol (W : Fin t → Fin L → ℂ) := (blockG W).det.re
def dropG (W : Fin t → Fin L → ℂ) (V : Matrix (Fin M) (Fin L) ℂ) :=
  V * Vᴴ - V * (Matrix.of W)ᴴ * (blockG W)⁻¹ * (Matrix.of W * Vᴴ)

theorem vol_nn (W : Fin t → Fin L → ℂ) : 0 ≤ vol W :=
  (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (Matrix.of W)).det_nonneg).1

theorem vol_cast (W : Fin t → Fin L → ℂ) : (vol W : ℂ) = (blockG W).det := by
  have h := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (Matrix.of W)).det_nonneg).2
  apply Complex.ext
  · rfl
  · exact h

theorem sub_vol (W : Fin t → Fin L → ℂ) {f : Fin r → Fin t}
    (hf : Function.Injective f) (hw : (blockG W).det ≠ 0) :
    (blockG (W ∘ f)).det ≠ 0 := by
  have hd : (blockG W).PosDef :=
    (posSemidef_self_mul_conjTranspose (Matrix.of W)).posDef_iff_det_ne_zero.mpr hw
  exact (posSemidef_self_mul_conjTranspose (Matrix.of (W ∘ f))).posDef_iff_det_ne_zero.mp
    (hd.submatrix hf)

def pushRow (W : Fin t → Fin L → ℂ) (v : Fin L → ℂ) : Fin (t+1) → Fin L → ℂ :=
  Fin.snoc W v

@[simp] theorem push_left (W : Fin t → Fin L → ℂ) (v : Fin L → ℂ) (i : Fin t) :
    pushRow W v i.castSucc = W i := Fin.snoc_castSucc .. 

@[simp] theorem push_right (W : Fin t → Fin L → ℂ) (v : Fin L → ℂ) :
    pushRow W v (Fin.last _) = v := Fin.snoc_last .. 

theorem block_push (W : Fin t → Fin L → ℂ) (V : Matrix (Fin M) (Fin L) ℂ) (j : Fin M) :
    (blockG (pushRow W (V j))).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (blockG W) ((Matrix.of W * Vᴴ).submatrix id (fun _ : Fin 1 => j))
        ((V * (Matrix.of W)ᴴ).submatrix (fun _ : Fin 1 => j) id)
        ((V * Vᴴ).submatrix (fun _ : Fin 1 => j) (fun _ : Fin 1 => j)) := by
  have h (i : Fin 1) : Fin.natAdd t i = Fin.last t := by
    rw [Subsingleton.elim i 0]; rfl
  have hc (i : Fin t) : Fin.castAdd 1 i = i.castSucc := rfl
  ext (x|x) (y|y) <;>
    simp [blockG, Matrix.mul_apply, h, hc]

theorem free_schur (W : Fin t → Fin L → ℂ) (V : Matrix (Fin M) (Fin L) ℂ) (j : Fin M) :
    (blockG (pushRow W (V j))).det = (blockG W).det * dropG W V j j := by
  by_cases hh : (blockG W).det = 0
  · rw [hh, zero_mul]
    by_contra hn
    have h := sub_vol _ (Fin.castSucc_injective t) hn
    simp only [Function.comp_def, push_left] at h
    exact h hh
  let _ := invertibleOfIsUnitDet (blockG W) (isUnit_iff_ne_zero.mpr hh)
  rw [← det_submatrix_equiv_self (finSumFinEquiv (m:=t) (n:=1)),block_push,
    det_fromBlocks₁₁,invOf_eq_nonsing_inv,det_fin_one]
  rfl

theorem free_bound (W : Fin t → Fin L → ℂ) (v : Fin L → ℂ) :
    vol (pushRow W v) ≤ vol W * ∑ k, ‖v k‖^2 := by
  let V : Matrix (Fin 1) (Fin L) ℂ := Matrix.of (fun _ => v)
  let G := V * (Matrix.of W)ᴴ
  have hp : (blockG W).PosSemidef := posSemidef_self_mul_conjTranspose _
  have hq : 0 ≤ ((G * (blockG W)⁻¹ * Gᴴ) 0 0).re :=
    (Complex.nonneg_iff.mp (hp.inv.mul_mul_conjTranspose_same G).diag_nonneg).1
  have h1 : ((V * Vᴴ) 0 0).re = ∑ k, ‖v k‖^2 := by
    simp [Matrix.mul_apply,V,Complex.re_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
  have hg : Matrix.of W * Vᴴ = Gᴴ := by simp [G]
  change (blockG (pushRow W (V 0))).det.re ≤ _
  rw [free_schur W V 0, ← vol_cast,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,dropG, hg, Matrix.sub_apply,
    Complex.sub_re,h1]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hq) (vol_nn W)

theorem free_sum (W : Fin t → Fin L → ℂ) {V : Matrix (Fin M) (Fin L) ℂ}
    (hv : Vᴴ * V = 1) :
    ∑ i, vol (pushRow W (V i)) = ((L:ℝ)-t) * vol W := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,vol_cast,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_natCast,free_schur W V,← mul_sum]
  change (blockG W).det * (dropG W V).trace = _
  by_cases hh : (blockG W).det = 0
  · simp [hh]
  let F := Matrix.of W
  have hu := isUnit_iff_ne_zero.mpr hh
  have he : (V * Fᴴ * (blockG W)⁻¹ * (F * Vᴴ)).trace = (t:ℂ) := by
    rw [trace_mul_cycle, ← Matrix.mul_assoc (F * Vᴴ), Matrix.mul_assoc F, hv, Matrix.mul_one,
      show F * Fᴴ = blockG W from rfl, mul_nonsing_inv _ hu,trace_one,Fintype.card_fin]
  rw [dropG,trace_sub,he,trace_mul_comm,hv,trace_one,Fintype.card_fin,mul_comm]

end Mimics.Quad

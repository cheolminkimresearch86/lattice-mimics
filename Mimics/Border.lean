module

public import Mimics.Projection
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

open Matrix FiniteLaw
open scoped Matrix ComplexConjugate

variable (K : Matrix ι ι ℂ) (i : ι) (I : Finset ι)

def tip (z : ℂ) : Matrix Unit Unit ℂ := .of fun _ _ => z
def rowAt : Matrix Unit I ℂ := .of fun _ j => K i j
def colAt : Matrix I Unit ℂ := .of fun j _ => K j i
def tile : Matrix I I ℂ := K.submatrix Subtype.val Subtype.val
def border (z : ℂ) := fromBlocks (tip z) (rowAt K i I) (colAt K i I) (tile K I)

theorem insert_det (hi : i ∉ I) :
    minor K (insert i I) = (border K i I (K i i)).det := by
  let f : (Unit ⊕ I) → ↥(insert i I) := Sum.elim (fun _ => ⟨i,mem_insert_self _ _⟩)
    (fun j => ⟨j,mem_insert_of_mem j.property⟩)
  have hb : Function.Bijective f := by
    constructor
    · rintro (⟨⟩|x) (⟨⟩|y) h
      · rfl
      · exact (hi ((show i = y.val from congrArg Subtype.val h).symm ▸ y.property)).elim
      · exact (hi ((show x.val = i from congrArg Subtype.val h) ▸ x.property)).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun t : ↥(insert i I) => t.val) h))
    · rintro ⟨x,hx⟩
      rcases mem_insert.mp hx with rfl|h
      · exact ⟨Sum.inl (),rfl⟩
      · exact ⟨Sum.inr ⟨x,h⟩,rfl⟩
  let e := Equiv.ofBijective f hb
  have he : (tile K (insert i I)).submatrix e e = border K i I (K i i) := by
    ext (x|x) (y|y) <;> rfl
  rw [← he,det_submatrix_equiv_self]
  rfl

theorem border_sub (z : ℂ) :
    (border K i I (z-1)).det = (border K i I z).det - minor K I := by
  let A := border K i I z
  let U := border K i I (z-1)
  let V := fromBlocks (tip 1) 0 (colAt K i I) (tile K I)
  let o : Unit ⊕ I := Sum.inl ()
  have h1 : A.updateRow o (U o) = U := by
    ext (⟨⟩|x) y
    · simp [o]
    · cases y <;> simp [o,A,U,border]
  have h2 : A.updateRow o (V o) = V := by
    ext (⟨⟩|x) y
    · simp [o]
    · cases y <;> simp [o,A,V,border]
  have h3 : U o + V o = A o := by
    funext y
    cases y <;> simp [U,V,o,A,border,tip]
  have h := det_updateRow_add A o (U o) (V o)
  rw [h1,h2,h3,updateRow_eq_self] at h
  have he : V.det = minor K I := by
    rw [show V = _ from rfl,det_fromBlocks_zero₁₂,det_unique]
    simp [tip,tile,minor]
  rw [he] at h
  exact eq_sub_of_add_eq h.symm

def pivot (z : ℂ) : Matrix ι ι ℂ := .of fun j k => K j k - K j i * z⁻¹ * K i k

theorem border_schur {z : ℂ} (hz : z ≠ 0) :
    (border K i I z).det = z * minor (pivot K i z) I := by
  let _ := invertibleOfIsUnitDet (tip z) (by rw [det_unique]; exact isUnit_iff_ne_zero.mpr hz)
  have ht : ⅟(tip z) = tip z⁻¹ := by
    have he : tip z⁻¹ * tip z = 1 := by
      ext ⟨⟩ ⟨⟩
      simp [tip,Matrix.mul_apply,hz]
    exact left_inv_eq_right_inv he (mul_invOf_self _ ) |>.symm
  rw [border,det_fromBlocks₁₁,ht,det_unique]
  change z * _ = _
  congr 2
  ext x y
  simp [tile,colAt,rowAt,pivot,tip,Matrix.mul_apply]

end Mimics.Cover

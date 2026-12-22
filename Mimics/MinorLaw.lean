module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
/-! Paper I §2.2. A row expansion proof of the finite inclusion identity.
The first identity is purely algebraic. It makes no positivity assumption. -/
noncomputable section
open Matrix Finset
namespace Mimics.FiniteLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R] (K : Matrix ι ι R)

def rows (F S : Finset ι) : Matrix ι ι R :=
  .of fun i j => if i ∈ F then (1 : Matrix ι ι R) i j
    else if i ∈ S then K i j else (1 - K) i j

def atom (S : Finset ι) : R := (rows K ∅ S).det
def minor (I : Finset ι) : R := (K.submatrix (fun i : I => i.val) Subtype.val).det

theorem split_row (F I : Finset ι) (a : ι) (ha : a ∉ F) (hi : a ∉ I) :
    (rows K F I).det + (rows K F (insert a I)).det = (rows K (insert a F) I).det := by
  let A := rows K F I
  have he : A.updateRow a ((1 - K) a) = rows K F I := by
    ext i j
    by_cases h : i = a <;> simp [updateRow_apply, h, A, rows, ha, hi]
  have ho : A.updateRow a (K a) = rows K F (insert a I) := by
    ext i j
    by_cases h : i = a <;> simp [updateRow_apply, h, A, rows, ha]
  have hf : A.updateRow a ((1 - K) a + K a) = rows K (insert a F) I := by
    ext i j
    by_cases h : i = a <;> simp [updateRow_apply, h, A, rows]
  rw [← hf, det_updateRow_add, he, ho]

theorem free_rows (F I : Finset ι) (h : Disjoint F I) :
    ∑ T ∈ F.powerset, atom K (I ∪ T) = (rows K F I).det := by
  induction F using Finset.induction_on generalizing I with
  | empty => simp [atom]
  | @insert a F ha ih =>
    obtain ⟨hi, hd⟩ := Finset.disjoint_insert_left.mp h
    rw [sum_powerset_insert ha, ih I hd]
    simp only [union_insert, ← insert_union]
    rw [ih _ (Finset.disjoint_insert_right.mpr ⟨ha, hd⟩)]
    exact split_row K F I a ha hi

theorem fixed_rows (I : Finset ι) : (rows K Iᶜ I).det = minor K I := by
  let e := Equiv.sumCompl (fun i => i ∈ I)
  let B := K.submatrix (fun i : I => i.val) (fun j : {j // j ∉ I} => j.val)
  have hb : (rows K Iᶜ I).submatrix e e =
      fromBlocks (K.submatrix (fun i : I => i.val) Subtype.val) B 0 1 := by
    ext i j
    cases i with
    | inl x => cases j <;> simp [e, rows, B, x.property]
    | inr x =>
      cases j with
      | inl y =>
        have hxy : x.val ≠ y.val := fun h => x.property (h.symm ▸ y.property)
        simp [e, rows, x.property, Matrix.one_apply, hxy]
      | inr y => simp [e, rows, x.property, Matrix.one_apply, Subtype.ext_iff]
  rw [← det_submatrix_equiv_self e, hb, det_fromBlocks_zero₂₁, det_one, mul_one]
  rfl

theorem inclusion (I : Finset ι) :
    ∑ S : Finset ι with I ⊆ S, atom K S = minor K I := by
  rw [← fixed_rows, ← free_rows K Iᶜ I disjoint_compl_left]
  refine sum_bij' (fun S _ => S \ I) (fun T _ => I ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro S _
    exact mem_powerset.mpr fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
  · intro T _
    exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
  · intro S h
    exact union_sdiff_of_subset (mem_filter.mp h).2
  · intro T h
    have ht := mem_powerset.mp h
    ext i
    by_cases hi : i ∈ I
    · have hn : i ∉ T := fun hx => (mem_compl.mp (ht hx)) hi
      simp [hi, hn]
    · simp [hi]
  · intro S h
    rw [union_sdiff_of_subset (mem_filter.mp h).2]

theorem normalized : ∑ S : Finset ι, atom K S = 1 := by
  simpa [minor] using inclusion K ∅

end Mimics.FiniteLaw

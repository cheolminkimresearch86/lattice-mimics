module

public import Mimics.Subsample

@[expose] public section
noncomputable section
namespace Mimics.Stable
open Finset Mimics.Cover Mimics.Thin
open scoped ComplexConjugate Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]

open Matrix Mimics.FiniteLaw
variable (K : Matrix ι ι ℂ) (z : ι → ℂ)

def weighted (F I : Finset ι) : Matrix ι ι ℂ :=
  .of fun i j => if i ∈ F then (1-K) i j + z i * K i j
    else if i ∈ I then K i j else (1-K) i j

theorem weighted_split (F I : Finset ι) (a : ι) (ha : a ∉ F) (hi : a ∉ I) :
    (weighted K z F I).det + z a * (weighted K z F (insert a I)).det =
      (weighted K z (insert a F) I).det := by
  let A := weighted K z F I
  have he : A.updateRow a ((1-K) a) = weighted K z F I := by
    ext i j
    by_cases h : i = a <;> simp [updateRow_apply, h, A, weighted, ha, hi]
  have ho : A.updateRow a (K a) = weighted K z F (insert a I) := by
    ext i j
    by_cases h : i = a <;> simp [updateRow_apply, h, A, weighted, ha]
  have hf : A.updateRow a ((1-K) a + z a • K a) = weighted K z (insert a F) I := by
    ext i j
    by_cases h : i = a <;> simp [updateRow_apply, h, A, weighted]
  rw [← hf, det_updateRow_add,det_updateRow_smul,he,ho]

theorem weighted_free (F I : Finset ι) (h : Disjoint F I) :
    ∑ T ∈ F.powerset, atom K (I ∪ T) * ∏ i ∈ T, z i = (weighted K z F I).det := by
  induction F using Finset.induction_on generalizing I with
  | empty => simp [atom,rows,weighted]
  | @insert a F ha ih =>
    obtain ⟨hi,hd⟩ := Finset.disjoint_insert_left.mp h
    rw [sum_powerset_insert ha,ih I hd,← weighted_split K z F I a ha hi]
    simp only [union_insert,← insert_union]
    rw [← ih _ (Finset.disjoint_insert_right.mpr ⟨ha,hd⟩),mul_sum]
    congr 1
    apply sum_congr rfl
    intro T hT
    rw [prod_insert (fun hx => ha (mem_powerset.mp hT hx))]
    ring

def gen (w : Weight ι) (s : Family ι) (z : ι → ℂ) := ∑ T ∈ s, (w T : ℂ) * ∏ i ∈ T, z i

theorem gen_det {κ : Type} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ ℂ}
    (hv : Vᴴ * V = 1) :
    gen (weight V) univ z =
      (1 - V * Vᴴ + diagonal z * (V * Vᴴ)).det := by
  have h := weighted_free (V * Vᴴ) z univ ∅ (disjoint_empty_right _)
  have he : weighted (V * Vᴴ) z univ ∅ = 1 - V * Vᴴ + diagonal z * (V * Vᴴ) := by
    ext i j
    simp [weighted,diagonal_mul]
  rw [he] at h
  simpa only [gen,powerset_univ,empty_union,weight_atom V hv] using h

end Mimics.Stable

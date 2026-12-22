module

public import Mimics.Principal
public import Mimics.ForgetOrder

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Matrix
namespace Mimics.Hole
open Mimics.FiniteLaw Mimics.Labels Mimics.Stable
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
variable (A : Matrix ι ι ℂ)

theorem principal_sum (t : ℂ) :
    (1 + t • A).det = ∑ I, minor A I * t ^ I.card := by
  have h := weighted_free A (fun _ => 1 + t) univ ∅ (disjoint_empty_right _)
  have he : weighted A (fun _ => 1 + t) univ ∅ = 1 + t • A := by
    ext i j
    simp only [weighted, of_apply, mem_univ, ite_true, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [he] at h
  simp only [powerset_univ,empty_union] at h
  rw [← h]
  have hx (S : Finset ι) : ∏ _i ∈ S, (1+t) =
      ∑ I, if I ⊆ S then t ^ I.card else 0 := by
    simp_rw [add_comm (1:ℂ)]
    rw [prod_add (fun _ => t) (fun _ => 1), ← sum_filter,
      show univ.filter (· ⊆ S) = S.powerset by ext; simp]
    simp
  simp_rw [hx,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [← inclusion A I,sum_filter,sum_mul]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : I ⊆ S <;> simp [h]

theorem ordered_minor (x : Fin r → ι) :
    (A.submatrix x x).det / (r.factorial : ℂ) =
      ∑ I with I.card = r, minor A I * (permMass I x : ℂ) := by
  by_cases hx : Function.Injective x
  · have hc := (full_sites x).mpr hx
    rw [sum_eq_single (sitesOf x)]
    · rw [perm_own _ hc,ite_eq_left rfl,minor,← det_submatrix_equiv_self (index x hx)]
      simp only [Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,one_mul]
      rfl
    · intro I hI hn
      rw [perm_own _ (mem_filter.mp hI).2,ite_eq_right (Ne.symm hn)]
      simp
    · simp [hc]
  · obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hx
    rw [det_zero_of_row_eq hne (by ext k; simp [he]),zero_div]
    symm
    refine sum_eq_zero fun I hI => ?_
    have hc := (mem_filter.mp hI).2
    have hm : sitesOf x ≠ I := fun e => hx ((full_sites x).mp (e.symm ▸ hc : (sitesOf x).card = r))
    rw [perm_own _ hc,ite_eq_right hm]
    simp

theorem coeff_minor (r : ℕ) :
    (∑ x : Fin r → ι, (A.submatrix x x).det) / (r.factorial : ℂ) =
      ∑ I with I.card = r, minor A I := by
  rw [div_eq_mul_inv,sum_mul]
  simp_rw [← div_eq_mul_inv]
  simp_rw [ordered_minor]
  rw [sum_comm]
  refine sum_congr rfl fun I hI => ?_
  rw [← mul_sum,← Complex.ofReal_sum,perm_sum I (mem_filter.mp hI).2.ge]
  simp

end Mimics.Hole

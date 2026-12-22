module

public import Mimics.VanderLast

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}

open scoped ComplexOrder
variable {n r : ℕ}

def pinDiff (w : Fin M → ℝ) (j : Fin M) (y : Fin s → Fin M) :=
  source (fun k => w k + pin j k) y - source w y

theorem pin_expand (w : Fin M → ℝ) (j : Fin M) (y : Fin s → Fin M) :
    pinDiff w j y = ∑ i, if y i = j then pinDiff w j y else 0 := by
  by_cases h : Function.Injective y
  · by_cases hj : j ∈ sitesOf y
    · obtain ⟨i,_,hi⟩ := mem_image.mp hj
      rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left hi]
      exact fun k _ hn => ite_eq_right fun e => hn (h (e.trans hi.symm))
    have hn (i) : y i ≠ j := fun e => hj (mem_image.mpr ⟨i,mem_univ i,e⟩)
    have hz : source (fun k => w k + pin j k) y = source w y := by
      simp [source,pin,hn]
    simp [pinDiff,hz]
  · have hz := not_ne_iff.mp (mt (alt_ne y).mp h)
    simp [pinDiff,source,hz]

theorem pin_last (w : Fin M → ℝ) (j : Fin M) (y : Fin n → Fin M) :
    pinDiff w j (Fin.snoc y j : Fin (n+1) → Fin M) = source w y * ‖gate y j‖^2 := by
  rw [pinDiff,source,source,Fin.prod_univ_castSucc,Fin.prod_univ_castSucc (n:=n)
    (fun i => w ((Fin.snoc y j : Fin (n+1) → Fin M) i)),alt_snoc,norm_mul,mul_pow]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  by_cases h : ∃ i, y i = j
  · obtain ⟨i,rfl⟩ := h
    have hg : gate y (y i) = 0 := prod_eq_zero (mem_univ i) (sub_self _)
    simp [hg]
  · push Not at h
    simp only [pin,ite_eq_right (h _),ite_true,add_zero,source]
    ring

theorem cofactor_last (w : Fin M → ℝ) (j : Fin M) :
    cofactor (n+1) w j = (n+1:ℕ) * ∑ y : Fin n → Fin M, source w y * ‖gate y j‖^2 := by
  have hs (i : Fin (n+1)) : (∑ y : Fin (n+1) → Fin M, if y i = j then pinDiff w j y else 0) =
      ∑ y : Fin n → Fin M, source w y * ‖gate y j‖^2 := by
    let e := Equiv.swap i (Fin.last n)
    rw [← Equiv.sum_comp (e.symm.arrowCongr (Equiv.refl (Fin M)))]
    change (∑ y : Fin (n+1) → Fin M, if (y ∘ e) i = j then pinDiff w j (y ∘ e) else 0) = _
    have hp (y : Fin (n+1) → Fin M) : pinDiff w j (y ∘ e) = pinDiff w j y := by
      rw [pinDiff,source_perm,source_perm]; rfl
    simp only [hp,Function.comp_apply,e,Equiv.swap_apply_left]
    rw [snoc_sum]
    simp [pin_last]
  rw [cofactor,←sum_sub_distrib]
  change ∑ y : Fin (n+1) → Fin M, pinDiff w j y = _
  conv => lhs; arg 2; ext y; rw [pin_expand]
  rw [sum_comm]
  simp_rw [hs]
  simp

end Mimics.Quad

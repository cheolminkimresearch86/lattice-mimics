module

public import Mimics.RaySum

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t n : ℕ} {A B : ℝ} {f w F : ℕ → ℝ}


theorem jump_flip (j : Fin M) (x : ℝ) : |factor M x j.val| = sn M (x-j.val) := by
  rw [← sn_neg,neg_sub];rfl

theorem half_safe (k : ℕ) (hk : k < M) (j : Fin M) :
    pot M n (half k - j.val) = log |factor M (half k) j.val| := by
  have hu : (k:ℝ)+1 ≤ M := by exact_mod_cast hk
  have hj : (j.val:ℝ)+1 ≤ M := by exact_mod_cast j.isLt
  have hn : half k - j.val ≠ 0 := by
    unfold half
    rcases lt_or_ge j.val k with h|h
    · have : (j.val:ℝ)+1 ≤ k := by exact_mod_cast h
      linarith
    · have : (k:ℝ) ≤ j.val := by exact_mod_cast h
      linarith
  rw [jump_flip]
  apply pot_exact _ hn
  unfold half
  rw [abs_lt]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) j.val]

theorem half_kernel (T : Finset (Fin M)) (j y : Fin M) :
    zShift T j y = ∑ k ∈ range M, (mark T k:ℝ) * kernel j y (1/2) k := by
  refine sum_congr rfl fun k hk => ?_
  change (mark T k:ℝ) * _ = (mark T k:ℝ) *
    (pot M (sep j y) (half k - j.val) - pot M (sep j y) (half k - y.val))
  rw [half_safe k (mem_range.mp hk),half_safe k (mem_range.mp hk)]
  rfl

theorem int_safe {k j : Fin M} (hne : k ≠ j) :
    pot M n ((k.val:ℝ)-j.val) = log |factor M k.val j.val| := by
  rw [jump_flip]
  apply pot_exact
  · exact sub_ne_zero.mpr (by exact_mod_cast (show k.val ≠ j.val from fun e => hne (Fin.ext e)))
  · rw [← gap_real];exact_mod_cast gap_lt k j

theorem int_cut {j y : Fin M} (h : j ≠ y) : kernel j y 0 y.val = 0 := by
  have hd := (disp_prop h).2
  have hp := (disp_prop h).1
  have hh := pot_ray hp hd.1 hd.2 le_rfl (by exact_mod_cast (show 0 < M by omega))
  rw [ray,ite_eq_left (Or.inl rfl)] at hh
  rw [kernel,sub_zero,sub_self,show (y.val:ℝ)-j.val = 0-((j.val:ℝ)-y.val) by ring,pot_disp h]
  exact hh

theorem point_kernel {T : Finset (Fin M)} {j y : Fin M} (hj : j ∉ T) (hy : y ∈ T) :
    pShift T j y = ∑ k ∈ range M, (bit T k:ℝ) * kernel j y 0 k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => (bit T k:ℝ)*kernel j y 0 k) M]
  have hb (k : Fin M) : (bit T k.val:ℝ) * kernel j y 0 k.val =
      if k ∈ T then kernel j y 0 k.val else 0 := by simp [bit,hit_fin]
  simp_rw [hb]
  rw [← sum_filter,show (univ.filter (fun k => k ∈ T)) = T by ext; simp,
    ← sum_erase_add T _ hy,int_cut (show j ≠ y from fun e => hj (e ▸ hy)),add_zero]
  refine sum_congr rfl fun k hk => ?_
  have h : k ≠ j := fun e => hj (e ▸ (mem_erase.mp hk).2)
  rw [kernel,sub_zero,int_safe h,int_safe (mem_erase.mp hk).1]
  rfl

end Mimics.Quad

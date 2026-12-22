module

public import Mimics.GridMass
public import Mimics.ScalarTests
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}


def node (j : Fin M) := wave (2 * angle M j.val)
def gate (x : Fin t → Fin M) (j : Fin M) := ∏ i, (node j - node (x i))
def base (x : Fin t → Fin M) (j : Fin M) := ‖gate x j‖ ^ 2
def altDet (x : Fin t → Fin M) := (vandermonde (node ∘ x)).det
def mode (m : ℤ) (j : Fin M) := tone M (2*m) j.val

theorem node_inj : Function.Injective (@node M) := by
  intro i j h
  by_contra he
  have hn : (i.val:ℝ) - j.val ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show i.val ≠ j.val from fun e => he (Fin.ext e)))
  have hu : |(i.val:ℝ) - j.val| < M := by
    have hi : (i.val:ℝ) < M := by exact_mod_cast i.isLt
    have hj : (j.val:ℝ) < M := by exact_mod_cast j.isLt
    exact abs_lt.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val],
      by linarith [Nat.cast_nonneg (α := ℝ) j.val]⟩
  have hd : wave (2 * angle M ((i.val:ℝ)-j.val)) = 1 := by
    rw [show 2 * angle M ((i.val:ℝ)-j.val) = 2 * angle M i.val - 2 * angle M j.val by
        unfold angle; ring, wave_sub]
    exact (div_eq_one_iff_eq (wave_ne _)).mpr h
  have hg := wave_diff (angle M ((i.val:ℝ)-j.val))
  rw [hd,sub_self] at hg
  exact (mul_ne_zero (mul_ne_zero (wave_ne _) (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    (Complex.ofReal_ne_zero.mpr (sin_angle_ne hu hn))) hg.symm

theorem alt_ne (x : Fin t → Fin M) : altDet x ≠ 0 ↔ Function.Injective x := by
  rw [altDet,det_vandermonde_ne_zero_iff]
  exact ⟨fun h => h.of_comp,fun h => node_inj.comp h⟩

theorem base_zero (x : Fin t → Fin M) (i : Fin t) : base x (x i) = 0 := by
  have hg : gate x (x i) = 0 := prod_eq_zero (mem_univ i) (sub_self (node (x i)))
  simp [base,hg]

theorem base_pos (x : Fin t → Fin M) (j : Fin M) (h : ∀ i, j ≠ x i) :
    0 < base x j := by
  have hg : gate x j ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    sub_ne_zero.mpr (node_inj.ne (h i))
  exact pow_pos (norm_pos_iff.mpr hg) _

theorem base_off (x : Fin t → Fin M) : OnComplement (sitesOf x) (base x) := by
  constructor
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact base_zero x i
  · exact fun j hj => base_pos x j fun i e => hj (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)

theorem mode_nat (j : Fin M) (k : ℕ) : mode k j = node j ^ k := by
  simp only [mode,tone,node,wave_pow]
  push_cast
  congr 1
  ring

theorem mode_add (j : Fin M) (m n : ℤ) : mode (m+n) j = mode m j * mode n j := by
  rw [mode,mul_add,tone_add]; rfl

theorem mode_neg (j : Fin M) (m : ℤ) : mode (-m) j = conj (mode m j) := by
  simp [mode,tone]

@[simp] theorem mode_zero (j : Fin M) : mode 0 j = 1 := by simp [mode,tone]

end Mimics.Quad

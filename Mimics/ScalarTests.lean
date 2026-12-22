module

public import Mimics.ScalarRoots

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar


variable {M D : ℕ} {w v : Fin M → ℝ}

def sums (w : Fin M → ℝ) (b : ℤ) : ℂ :=
  ∑ j : Fin M, (w j:ℂ) * tone M (2*b) j.val

def Match (D : ℕ) (w v : Fin M → ℝ) : Prop :=
  ∀ b : ℤ, |b| ≤ (D:ℤ) → sums w b = sums v b

def OnComplement (T : Finset (Fin M)) (w : Fin M → ℝ) : Prop :=
  (∀ j ∈ T, w j = 0) ∧ (∀ j ∉ T, 0 < w j)

def Determined (D : ℕ) (w : Fin M → ℝ) : Prop :=
  ∀ v, (∀ j, 0 ≤ v j) → Match D w v → v = w

theorem sums_exp (w : Fin M → ℝ) (b : ℤ) :
    sums w b = ∑ j : Fin M, (w j:ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * b * j.val / M) := by
  apply sum_congr rfl
  intro i _
  unfold tone wave angle
  push_cast
  congr 2
  ring

theorem match_moments (h : Match D w v) {b : ℤ} (hb : |b| ≤ (D:ℤ)) :
    ∑ j, ((v j - w j:ℝ):ℂ) * tone M (2*b) j.val = 0 := by
  simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  exact sub_eq_zero.mpr (h b hb).symm

theorem low_test (h : Match D w v) (Z : List ℝ) (he : Z.length%2 = 0)
    (hl : Z.length ≤ 2*D) :
    ∑ j, (v j - w j) * mask M Z j.val = 0 := by
  have hm := annihilate (fun j => ((v j - w j:ℝ):ℂ)) Z 0 (by
    intro k hk hu hp
    rw [show (0:ℤ)+k = 2*(k/2) by omega]
    exact match_moments h (by rw [abs_le]; omega))
  apply Complex.ofReal_injective
  simpa only [tone,Int.cast_zero,zero_mul,wave_zero,mul_one,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_zero] using hm

theorem high_test (he : M%2 = 0) (Z : List ℝ) (hz : Z.length%2 = 0)
    (hl : 2*D + Z.length < M) {b : ℤ} (hb : |b| ≤ (D:ℤ)) :
    sums (fun j : Fin M => (-1:ℝ)^j.val * mask M Z j.val) b = 0 := by
  have hm : 0 < M := by omega
  rw [abs_le] at hb
  have hh := annihilate (M:=M) (fun _ => 1) Z (M+2*b) (by
    intro k hk hu hp
    let t := (M+2*b+k)/2
    have ht : (M:ℤ)+2*b+k = 2*t := by dsimp [t];omega
    simp only [one_mul,ht]
    exact ordinary_cancel t (by omega) (by omega))
  simp only [one_mul,tone_add M (M:ℤ) (2*b),tone_top hm] at hh
  rw [sums,← hh]
  apply sum_congr rfl
  intro j _
  rw [Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem sums_add (w u : Fin M → ℝ) (t : ℝ) (b : ℤ) :
    sums (fun j => w j + t * u j) b = sums w b + t * sums u b := by
  simp only [sums,Complex.ofReal_add,Complex.ofReal_mul,add_mul,sum_add_distrib,
    mul_sum,mul_assoc]

end Mimics.Scalar

module

public import Mimics.CycleGauge
public import Mathlib.Data.Int.ModEq

@[expose] public section
/-! Sampling integer coordinates modulo the cycle length. -/
noncomputable section
open Finset Matrix
namespace Mimics.Cycle

variable {M L : ℕ}

def residue (hm : 0 < M) (i : ℤ) : Fin M :=
  ⟨(i % (M : ℤ)).toNat, by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < M by omega)
    omega⟩

theorem residue_val (hm : 0 < M) (i : ℤ) : ((residue hm i).val : ℤ) = i % (M : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem residue_add (hm : 0 < M) (i : ℤ) :
    ((residue hm i).val : ℝ) + (↑(i / (M : ℤ)) : ℝ) * M = (i : ℝ) := by
  have h := Int.emod_add_mul_ediv i M
  rw [← residue_val hm i, mul_comm] at h
  exact_mod_cast h

theorem residue_raw (hm : 0 < M) (L : ℕ) (i j : ℤ) :
    raw M L ((residue hm i).val - ((residue hm j).val : ℝ)) = raw M L (i - (j : ℝ)) := by
  rw [← raw_period hm L _ (i / (M : ℤ) - j / M)]
  congr 1
  push_cast
  linarith [residue_add hm i, residue_add hm j]

theorem residue_eq (hm : 0 < M) (i j : ℤ) :
    residue hm i = residue hm j ↔ (M : ℤ) ∣ i - j := by
  rw [← Int.modEq_iff_dvd, Int.ModEq, ← residue_val hm i, ← residue_val hm j]
  simp [Fin.ext_iff, eq_comm]

theorem residue_inj (hm : 0 < M) {i j : ℤ} (h : |(i : ℝ) - j| < (M : ℝ))
    (he : residue hm i = residue hm j) : i = j := by
  have hd := (residue_eq hm i j).mp he
  have hl : |i - j| < (M : ℤ) := by exact_mod_cast h
  rw [abs_lt] at hl
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))

/-- All inclusions, before taking a limit. The image counts a repeated residue once. -/
def inc (hm : 0 < M) (L : ℕ) (I : Finset ℤ) : ℝ :=
  ∑ S : Finset (Fin M) with I.image (residue hm) ⊆ S, prob M L S

theorem inc_det (hm : 0 < M) (hl : 0 < L) (h : L ≤ M) (I : Finset ℤ)
    (hd : ∀ i j : I, |(i.val : ℝ) - j.val| < (M : ℝ)) :
    inc hm L I = (Matrix.of fun i j : I => central M L (i.val - (j.val : ℝ))).det := by
  let J := I.image (residue hm)
  let f : I → J := fun i => ⟨residue hm i.val, mem_image_of_mem _ i.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact Subtype.ext (residue_inj hm (hd i j) (congrArg Subtype.val hij))
    · intro j
      obtain ⟨i,hi,hij⟩ := mem_image.mp j.property
      exact ⟨⟨i,hi⟩, Subtype.ext hij⟩
  let e : I ≃ J := Equiv.ofBijective f hf
  apply Complex.ofReal_injective
  unfold inc
  rw [prob_inclusion h hm, ← det_submatrix_equiv_self e, ← det_gauge hl (fun i : I => (i.val : ℝ)) hd]
  congr 1
  ext i j
  exact residue_raw hm L _ _

end Mimics.Cycle

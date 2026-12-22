module

public import Mimics.ConditionalKernel

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

open Matrix FiniteLaw
open scoped Matrix ComplexConjugate
variable {K : Matrix ι ι ℂ} {s : Family ι} {w : Weight ι} {i j : ι}

theorem intersect_symm (s : Family ι) (i j : ι) :
    yes (yes s j) i = yes (yes s i) j := by
  ext; simp [yes,and_left_comm,and_comm]

theorem pair_iff : Pair w s i j ↔ mass w (yes (yes s j) i) * mass w s ≤
    mass w (yes s i)*mass w (yes s j) := by
  unfold Pair
  rw [split_yes_mass w s i j, split_mass w s j]
  constructor <;> intro h <;> linarith

theorem pair_symm : Pair w s i j ↔ Pair w s j i := by
  rw [pair_iff, pair_iff, intersect_symm, mul_comm (mass w (yes s i))]

theorem pair_fixed (hw : ∀ t, 0 ≤ w t) (hj : ¬ Varies w s j) : Pair w s i j := by
  have hz (t : Family ι) (he : mass w t = 0) : mass w (yes t i) = 0 :=
    le_antisymm ((yes_mass_le w t i hw).trans_eq he) (mass_nonneg _ _ hw)
  unfold Pair
  rcases (mass_nonneg w (yes s j) hw).eq_or_lt with h1|h1
  · rw [hz _ h1.symm,← h1,zero_mul,mul_zero]
  rcases (mass_nonneg w (no s j) hw).eq_or_lt with h0|h0
  · rw [hz _ h0.symm,← h0,mul_zero,zero_mul]
  exact (hj ⟨h1,h0⟩).elim

theorem pair_deficit (hk : K.IsHermitian) (hd : DetRep w s K)
    (hi : Varies w s i) (hj : Varies w s j) (hn : i ≠ j) :
    mass w (yes s i)*mass w (yes s j) - mass w (yes (yes s j) i)*mass w s =
      mass w s ^ 2 * Complex.normSq (K i j) := by
  have he : j ∉ ({i} : Finset ι) := by simpa using hn.symm
  have hp := pin_formula hd hj {i} (by simpa using hi) he
  rw [incl_at,border_schur _ _ _ (occ_ne hd hj),minor_at,pivot,of_apply] at hp
  have hs : conj (K i j) = K j i := hk.apply j i
  have h0 := occ_ne hd hj
  apply Complex.ofReal_injective
  push_cast
  rw [hp,occ_weight hd hi,occ_weight hd hj,← Complex.mul_conj,hs]
  field_simp
  ring

theorem dpp_pair (hw : ∀ t, 0 ≤ w t) (hs : Admissible w s) (hn : i ≠ j) :
    Pair w s i j := by
  by_cases hi : Varies w s i
  · by_cases hj : Varies w s j
    · obtain ⟨K,hk,hd⟩ := hs
      rw [pair_iff,← sub_nonneg,pair_deficit hk hd hi hj hn]
      exact mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
    · exact pair_fixed hw hj
  · exact pair_symm.mpr (pair_fixed hw hi)

theorem determinant_pairs (hw : ∀ t, 0 ≤ w t) :
    ClosedPairs w (Admissible w) where
  inside _ hs i := (pinning hw hs i).1
  outside _ hs i := (pinning hw hs i).2
  pair _ hs _ _ hn := dpp_pair hw hs hn

end Mimics.Cover

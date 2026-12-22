module

public import Mimics.Pinning

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

open Matrix FiniteLaw
open scoped Matrix ComplexConjugate
variable {K : Matrix ι ι ℂ} {s : Family ι} {w : Weight ι} {i j : ι}

theorem kernel_yes (hw : ∀ t, 0 ≤ w t) (hd : DetRep w s K) (hv : Varies w s i) :
    DetRep w (yes s i) (pivot K i (K i i)) := by
  intro I hI
  have hi : i ∉ I := fun h => yes_fixed s i w (hI i h)
  have ht := pin_formula hd hv I (fun j hj => varies_mono hw (filter_subset _ _) (hI j hj)) hi
  rwa [occ_weight hd hv, mul_assoc, ← border_schur K i I (occ_ne hd hv)]

theorem kernel_no (hw : ∀ t, 0 ≤ w t) (hd : DetRep w s K) (hv : Varies w s i) :
    DetRep w (no s i) (pivot K i (K i i-1)) := by
  intro I hI
  have hi : i ∉ I := fun h => no_fixed s i w (hI i h)
  have hc (j) (hj : j ∈ I) : Varies w s j := varies_mono hw (filter_subset _ _) (hI j hj)
  have ht := pin_formula hd hv I hc hi
  have hv' := congrArg Complex.ofReal (split_incl w s i I)
  rw [Complex.ofReal_add,hd I hc,ht] at hv'
  rw [vac_weight hd hv, mul_assoc, ← border_schur K i I (vac_ne hd hv),border_sub]
  linear_combination -hv'

theorem incl_zero (hw : ∀ t, 0 ≤ w t) (he : mass w s = 0) (I : Finset ι) :
    mass w (incl s I) = 0 :=
  le_antisymm ((mass_mono w hw (filter_subset _ _)).trans_eq he) (mass_nonneg _ _ hw)

theorem zero_rep (hw : ∀ t, 0 ≤ w t) (he : mass w s = 0) (K : Matrix ι ι ℂ) :
    DetRep w s K := by
  intro I _
  rw [incl_zero hw he,he]
  simp

theorem trivial_yes (hw : ∀ t, 0 ≤ w t) (hd : DetRep w s K) (he : mass w (no s i) = 0) :
    DetRep w (yes s i) K := by
  intro I hI
  have ht := hd I (fun j hj => varies_mono hw (filter_subset _ _) (hI j hj))
  rwa [split_incl w s i I,incl_zero hw he,add_zero,split_mass w s i,he,add_zero] at ht

theorem trivial_no (hw : ∀ t, 0 ≤ w t) (hd : DetRep w s K) (he : mass w (yes s i) = 0) :
    DetRep w (no s i) K := by
  intro I hI
  have ht := hd I (fun j hj => varies_mono hw (filter_subset _ _) (hI j hj))
  rwa [split_incl w s i I,incl_zero hw he,zero_add,split_mass w s i,he,zero_add] at ht

theorem pinning (hw : ∀ t, 0 ≤ w t) (hs : Admissible w s) (i : ι) :
    Admissible w (yes s i) ∧ Admissible w (no s i) := by
  obtain ⟨K,hk,hd⟩ := hs
  rcases (mass_nonneg w (yes s i) hw).eq_or_lt with h1|h1
  · exact ⟨⟨K,hk,zero_rep hw h1.symm K⟩,⟨K,hk,trivial_no hw hd h1.symm⟩⟩
  rcases (mass_nonneg w (no s i) hw).eq_or_lt with h0|h0
  · exact ⟨⟨K,hk,trivial_yes hw hd h0.symm⟩,⟨K,hk,zero_rep hw h0.symm K⟩⟩
  have hv : Varies w s i := ⟨h1,h0⟩
  have he : conj (K i i) = K i i := hk.apply i i
  exact ⟨⟨_,pivot_herm hk he i,kernel_yes hw hd hv⟩,
    ⟨_,pivot_herm hk (show conj (K i i-1) = K i i-1 by rw [map_sub,he,map_one]) i,
      kernel_no hw hd hv⟩⟩

end Mimics.Cover

module

public import Mimics.DyadicPrefix

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {f : ℕ → ℝ} {s r D N : ℕ} {B : ℝ}
theorem abel_inward (hs : 0<s) (hr : s ≤ r)
    (h : ∀ k, s ≤ k → k ≤ r → |mass f s (k-s)| ≤ B) :
    |weighted r s f| ≤ invRoot s*B := by
  let F := fun k => ∑ j ∈ Ico s k, f j
  have hf (k : ℕ) (hk : s ≤ k) (hl : k ≤ r) : |F k| ≤ B := by
    simpa only [mass,Nat.add_sub_of_le hk] using h k hk hl
  have hi (k : ℕ) (hk : s ≤ k) (hl : k ≤ r) :
      |weighted k s f - invRoot k*F k| ≤ (invRoot s - invRoot k)*B := by
    induction k, hk using Nat.le_induction with
    | base => simp [weighted,F]
    | succ k hk ih =>
      have h1 : weighted (k+1) s f = weighted k s f + invRoot k*f k := by
        unfold weighted invRoot;rw [sum_Ico_succ_top hk];ring
      have h2 : F (k+1) = F k + f k := sum_Ico_succ_top hk _
      have he : weighted (k+1) s f - invRoot (k+1)*F (k+1) =
          weighted k s f - invRoot k*F k + (invRoot k-invRoot (k+1))*F (k+1) := by
        rw [h1,h2];ring
      rw [he]
      have hn := sub_nonneg.mpr (invRoot_anti (hs.trans_le hk) (Nat.le_succ k))
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg hn]
      linarith only [ih (by omega),
        mul_le_mul_of_nonneg_left (hf (k+1) (by omega) hl) hn]
  have hn : 0 ≤ invRoot r := by unfold invRoot;positivity
  rw [← sub_add_cancel (weighted r s f) (invRoot r*F r)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hn]
  linarith only [hi r hr le_rfl,mul_le_mul_of_nonneg_left (hf r hr le_rfl) hn]

theorem tail_between (ha : Aligned N D f) (ht : Tails N D f)
    (i : ℕ) (hs : s = 2^i) (hr : s ≤ r) (hr' : r ≤ 2*s) (hd : r ≤ D) :
    |weighted D r f| ≤ cutoff N s + 320*√(budget N s 1) := by
  have hp : 0<s := by rw [hs];positivity
  have hi : 2^i ≤ D := by omega
  have hh : |weighted r s f| ≤ 320*√(budget N s 1) := by
    apply le_trans (abel_inward (B:=10*band N s 1) hp hr ?_)
    · unfold invRoot band
      field_simp;exact le_of_eq (by ring)
    · intro k _ hk
      have hh := prefix_dyadic ha i hi 1 (k-s) (by omega)
      rwa [one_mul,← hs] at hh
  have he' : weighted D r f = weighted D s f - weighted r s f :=
    eq_sub_of_add_eq' (sum_Ico_consecutive _ hr hd)
  rw [he']
  exact (abs_sub _ _).trans (add_le_add (by rw [hs];exact ht i hi) hh)

end Mimics.Cuts

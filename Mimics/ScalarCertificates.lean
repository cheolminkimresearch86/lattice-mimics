module

public import Mimics.ScalarSpectrum
public import Mimics.ScalarSigns
public import Mimics.ArcHalf

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar


variable {M : ℕ} (T : Finset (Fin M))

/-- The two masks on the real line, before restriction to the M sites. -/
theorem root_lists (he : M%2 = 0) (hm : 0 < M) :
    FirstList T (mult T) ∧ (low T).length = M - oddCount T ∧
    (high T).length = oddCount T ∧ (high T).Nodup ∧
    (low T).length%2 = 0 ∧ (high T).length%2 = 0 ∧
    Degree M ((M - oddCount T)/2) (mask M (low T)) ∧
    Degree M (oddCount T/2) (mask M (high T)) ∧
    Function.Periodic (mask M (low T)) (M:ℝ) ∧
    Function.Periodic (mask M (high T)) (M:ℝ) ∧
    (∀ j : Fin M, j ∉ T → mask M (low T) j.val = 0) ∧
    (∀ j ∈ T, 0 < signLow T * mask M (low T) j.val) ∧
    (∀ j ∈ T, 0 < signHigh T * (-1:ℝ)^j.val * mask M (high T) j.val) := by
  have hl : (low T).length%2 = 0 := by rw [low,root_length];exact (sizes T he).2.1
  have hh : (high T).length%2 = 0 := by rw [high_size];exact (sizes T he).1
  have hd := mask_degree M _ hl
  have hf := mask_degree M _ hh
  refine ⟨canonical_first T he,low_size T he,high_size T,high_nodup T he hm,hl,hh,
    ?_,?_,degree_periodic hm hd,degree_periodic hm hf,
    fun j hj => low_zero T hj,fun j hj => low_pos T he hj,fun j hj => high_pos T he hj⟩
  · rwa [low_size T he] at hd
  · rwa [high_size T] at hf

/-- Set version of Lemma 4.3. The half-step count is an actual intersection.
The first list may double any one interior site in each even gap. -/
theorem lemma_4_3_sets (he : M%2 = 0) (ht : T.Nonempty) {m : ℕ → ℕ}
    (h : FirstList T m) (a n : ℕ) (hn : n ≤ M) :
    |(∑ j ∈ range n, (1 - (m (a+j):ℤ))) - (line (arc T a n):ℤ)| ≤ 1 ∧
    0 ≤ (((high T).toFinset ∩ halfArc M a n).card:ℤ) - (line (arc T a n):ℤ) ∧
    (((high T).toFinset ∩ halfArc M a n).card:ℤ) - (line (arc T a n):ℤ) ≤ 1 := by
  have hm : 0 < M := by
    obtain ⟨i,_⟩ := ht
    exact Nat.zero_lt_of_lt i.isLt
  rw [half_in_arc T he hm a n hn]
  exact lemma_4_3_any he ht h a n

end Mimics.Scalar

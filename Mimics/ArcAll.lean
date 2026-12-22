module

public import Mimics.ArcChoice

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar


variable {M : ℕ} {T : Finset (Fin M)} {m : ℕ → ℕ}

theorem canonical_first (T : Finset (Fin M)) (he : M%2 = 0) : FirstList T (mult T) := by
  refine ⟨mult_period T he,fun j hj => by simp [mult,hj],
    fun j hj => by simp [mult,hj],?_⟩
  intro a d hg
  have hb := tally_balance T (a+1) (d-1)
  have hzero : tally (mark T) (a+1) (d-1) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    have hh := hg.2.2.2 (1+j) (by omega) (by omega)
    rw [add_assoc]
    simp [mark,hh]
  have hd := hg.1
  rw [hzero,target_extra T hg.2.1,show a+1+(d-1) = a+d by omega,(gap_mark T hg).2] at hb
  omega

theorem choice_ledger (he : M%2 = 0) (h : FirstList T m) (ht : T.Nonempty) :
    Ledger T m (fun j => used T m (j+M)) := by
  intro j
  dsimp only
  have hb : M ≤ j+M := by omega
  have hu (hj : hit T j = true) : used T m (j+M) = extra T j := by
    rw [used_target h ht hb (by rwa [hit_period]),extra_period T he]
  refine ⟨used_le h ht _ hb,hu,?_,?_⟩
  · intro hj
    rw [show j+1+M = j+M+1 by omega,used_step,hit_period]
    simp [hj]
  · rw [show j+1+M = j+M+1 by omega,used_step,hit_period,h.periodic]
    cases hh : hit T j with
    | false =>
      have hc := h.cover j hh
      rw [ite_eq_right (by decide),show mark T j = 0 by simp [mark,hh]]
      omega
    | true =>
      rw [ite_eq_left rfl,hu hh,h.zero _ hh]
      have ba := balance T j
      rw [mult,ite_eq_left hh,target_extra T hh] at ba
      exact ba

/-- Lemma 4.3 for any placement of the extra copies. A full turn keeps
its specified cut. The proof works for all lengths on the periodic lift. -/
theorem lemma_4_3_any (he : M%2 = 0) (ht : T.Nonempty) (h : FirstList T m) (a n : ℕ) :
    |(∑ j ∈ range n, (1 - (m (a+j):ℤ))) - (line (arc T a n):ℤ)| ≤ 1 ∧
    0 ≤ (tally (mark T) a n:ℤ) - (line (arc T a n):ℤ) ∧
    (tally (mark T) a n:ℤ) - (line (arc T a n):ℤ) ≤ 1 := by
  simpa [sum_sub_distrib,tally] using local_counts T (choice_ledger he h ht) a n

/-- Counting the translated half-step roots is counting marked endpoints. -/
theorem count_endpoints (T : Finset (Fin M)) (a n : ℕ) :
    tally (mark T) a n = ((range n).filter (fun j => mark T (a+j) = 1)).card := by
  have hc : ((range n).filter (fun j => mark T (a+j) = 1)).card =
      ∑ j ∈ range n, if mark T (a+j) = 1 then 1 else 0 := by
    rw [← sum_filter]
    simp
  rw [hc,tally]
  apply sum_congr rfl
  intro j _
  have := mark_le T (a+j)
  split <;> omega

end Mimics.Scalar

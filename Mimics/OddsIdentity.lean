module

public import Mimics.OddsRow
public import Mimics.CutSelection

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle
variable {ι : Type} {d M : ℕ}
theorem row_odds (hd : 0<d) (G : Blocks ι (2*d)) (i : ι) (x : Fin (2*d) → ℝ) :
    discreteOdds hd x (left G i) = 2*∑ k, grad G i k*x k := by
  rw [pair_cycle hd (left G i)]
  let g := fun n : ℕ => grad G i (residue (by omega : 0<2*d) ((left G i).val+n+1:ℤ)) *
      x (residue (by omega : 0<2*d) ((left G i).val+n+1:ℤ)) +
      grad G i (residue (by omega : 0<2*d) ((left G i).val-n:ℤ)) *
      x (residue (by omega : 0<2*d) ((left G i).val-n:ℤ))
  have he : ∑ n ∈ range d, g n = ∑ n ∈ Ico 1 d, g n := by
    rw [sum_Ico_eq_sub _ hd,sum_range_one,eq_comm,sub_eq_self]
    unfold g
    rw [right_coefficient _ hd i hd,left_coefficient _ hd i hd];simp
  change _ = 2*∑ n ∈ range d, g n
  rw [he,mul_sum]
  apply sum_congr rfl
  intro n hn
  have ⟨hp,hu⟩ := mem_Ico.mp hn
  unfold g
  rw [right_coefficient _ hd i hu,left_coefficient _ hd i hu,
    ite_eq_right (by omega : n≠0),ite_eq_right (by omega : n≠0)]
  ring
def bitsOf (T : Finset (Fin M)) (i : Fin M) : ℝ := if i ∈ T then 1 else 0
theorem canonical_odds (hd : 0<d) (G : Blocks ι (2*d)) (T : Finset (Fin (2*d)))
    (hc : Canon G T) {i : ι} (hi : Eligible G T i) :
    discreteOdds hd (bitsOf T) (left G i) = force G T i := by
  rw [row_odds hd G,grad_sum G T hc hi]
  simp [bitsOf]

theorem odds_const_mean (hd : 0<d) {L : ℕ} (hl : L ≤ 2*d) (i : Fin (2*d)) :
    E (prob (2*d) L) (fun T => discreteOdds hd (bitsOf T) i) = 0 := by
  have hm : 0<2*d := by omega
  have hh (j : Fin (2*d)) :
      E (prob (2*d) L) (fun T => bitsOf T j) =
        E (prob (2*d) L) (fun T => (Quad.bit T 0:ℝ)) := by
    have ht := Quad.avg_bit hm hl (le_refl L) j.val
    unfold Quad.avg at ht
    rw [full_rank hm hl] at ht
    have he (T : Finset (Fin (2*d))) : bitsOf T j = (Quad.bit T j.val:ℝ) := by
      simp [bitsOf,Quad.bit,Scalar.hit_fin]
    simp_rw [he];exact ht
  unfold discreteOdds
  rw [sumE _ _ (fun n T => 2*diff (2*d) n *
    (bitsOf T (residue hm (i.val+n+1:ℤ)) - bitsOf T (residue hm (i.val-n:ℤ))))]
  exact sum_eq_zero (fun n _ => by rw [mulE,subE,hh,hh,sub_self,mul_zero])

end Mimics.Cuts

module

public import Mimics.AllSigns

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
variable {ι : Type} [Fintype ι] {d : ℕ} (G : Blocks ι (2*d))
omit [Fintype ι] in
theorem grad_pair (i j : ι) :
    grad G i (left G j) - grad G i (right G j) = coupling G (i,j) := by
  by_cases h : i = j
  · subst j;simp [grad,coupling]
  · simp [coupling,h,grad,mixed,left,right,block_eq,Ne.symm h]

theorem local_odds (hd : 0<d) (T : Finset (Fin (2*d))) (x : ι → Bool)
    (hc : Canon G T) (hx : Live G T x) {i : ι} (hi : Eligible G T i) :
    discreteOdds hd (bitsOf (turn G T x)) (left G i) =
      force G T i + ∑ j, 2*coupling G (i,j)*bit (x j) := by
  have he : ∑ k, grad G i k * bitsOf (turn G T x) k = ∑ k ∈ turn G T x, grad G i k := by
    simp [bitsOf]
  rw [row_odds hd G,he,turn_sum G T x hc hx,grad_sum G T hc hi,mul_add,add_right_inj,mul_sum]
  exact sum_congr rfl fun j _ => by rw [grad_pair];ring

theorem odds_shift (hd : 0<d) (h : Sparse G) (T : Finset (Fin (2*d))) (x : ι → Bool)
    (hc : Canon G T) (hx : Live G T x) {i : ι} (hi : Eligible G T i) :
    |discreteOdds hd (bitsOf (turn G T x)) (left G i)-force G T i| ≤ 4/255 := by
  have hn (j : ι) : 0 ≤ coupling G (i,j) :=
    Real.one_le_exp_iff.mp (sub_nonneg.mp (interaction G (i,j)))
  rw [local_odds G hd T x hc hx hi,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  have he (j : ι) (_ : j ∈ univ) :
      |2*coupling G (i,j)*bit (x j)| ≤ 2*coupling G (i,j) := by
    have hh := hn j
    cases hv : x j <;> simp [bit,abs_of_nonneg hh];linarith
  apply (sum_le_sum he).trans
  rw [← mul_sum];linarith [row_sum G h i]

end Mimics.Cuts

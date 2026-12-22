module

public import Mimics.OddsWaves

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle Matrix
open scoped Matrix ComplexConjugate
variable {d M : ℕ}
def norm2 (x : Fin M → ℂ) := ∑ i, ‖x i‖^2
theorem norm2_dot (x : Fin M → ℂ) :
    (norm2 x:ℂ) = star x ⬝ᵥ x := by
  unfold norm2 dotProduct
  rw [Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => by
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self];rfl
theorem parseval_cycle (hm : 0<M) (x : Fin M → ℂ) :
    norm2 (Cycle.fourier M M *ᵥ x) = norm2 x := by
  apply Complex.ofReal_injective
  rw [norm2_dot,norm2_dot,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,
    fourier_orthogonal le_rfl hm,one_mulVec]
theorem diagonal_odds (hd : 0<d) (x : Fin (2*d) → ℂ) :
    convOdds hd (Cycle.fourier (2*d) (2*d) *ᵥ x) =
    Cycle.fourier (2*d) (2*d) *ᵥ (fun k => multiplier d k.val*x k) := by
  funext i
  let F := Cycle.fourier (2*d) (2*d)
  calc
    _ = ∑ k, convOdds hd (fun j => F j k) i * x k := by
      unfold convOdds
      simp only [sum_mul]
      rw [sum_comm (s:=univ)]
      refine sum_congr rfl fun n _ => ?_
      simp only [mulVec,dotProduct,← sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun k _ => by unfold F;ring
    _ = _ := by
      unfold F; simp only [conv_column,mulVec,dotProduct,mul_assoc]
theorem odds_bound (hd : 0<d) (x : Fin (2*d) → ℂ) :
    norm2 (convOdds hd x) ≤ (2*π)^2 * norm2 x := by
  let F := Cycle.fourier (2*d) (2*d)
  have hm : 0<2*d := by omega
  have he : F * Fᴴ = 1 := mul_eq_one_comm.mp (fourier_orthogonal le_rfl hm)
  let y := Fᴴ *ᵥ x
  have hx : x = F *ᵥ y := by unfold y;rw [mulVec_mulVec,he,one_mulVec]
  rw [hx]
  unfold F
  rw [diagonal_odds,parseval_cycle hm,parseval_cycle hm,norm2,norm2,mul_sum]
  apply sum_le_sum
  intro k _
  rw [norm_mul,mul_pow,multiplier_norm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (symbol_strict _ k.isLt).le _) (sq_nonneg _)

theorem spectral_test (hd : 0<d) (k : Fin (2*d)) {C : ℝ}
    (hc : 0≤C) (h : ∀ x, norm2 (convOdds hd x) ≤ C^2 * norm2 x) :
    4*|symbol d k.val| ≤ C := by
  let x := fun i => Cycle.fourier (2*d) (2*d) i k
  have he : norm2 (convOdds hd x) = (4*|symbol d k.val|)^2 * norm2 x := by
    rw [norm2,norm2,mul_sum]
    apply sum_congr rfl;intro i _
    unfold x;rw [conv_column,norm_mul,mul_pow,multiplier_norm,mul_comm]
  have hn : 0 < norm2 x := by
    apply sum_pos (fun i _ => ?_) ⟨k,mem_univ k⟩
    have hw : x i ≠ 0 := div_ne_zero (wave_ne _)
      (Complex.ofReal_ne_zero.mpr (by positivity))
    exact pow_pos (norm_pos_iff.mpr hw) _
  exact (sq_le_sq₀ (by positivity) hc).mp (le_of_mul_le_mul_right
    (he.symm.le.trans (h x)) hn)
open Filter Topology
theorem sharp_constant {C : ℝ} (hc : 0≤C)
    (h : ∀ d : ℕ, 2≤d → ∀ hd : 0<d, ∀ x, norm2 (convOdds hd x) ≤ C^2 * norm2 x) :
    2*π ≤ C := by
  apply le_of_tendsto symbol_limit
  filter_upwards [eventually_ge_atTop 2] with d hd
  exact spectral_test (show 0<d by omega) ⟨1,by omega⟩ hc (h d hd _)

end Mimics.Cuts

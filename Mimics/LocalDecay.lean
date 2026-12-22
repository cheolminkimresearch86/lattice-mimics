module

public import Mimics.LocalChord

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t s n D : ℕ} {γ : ℝ}


def cutoff (γ : ℝ) (r : ℕ) := ⌊(γ*r)^(4/5:ℝ)⌋₊
def loc (γ : ℝ) (y j : Fin M) := window γ (cutoff γ M) y j
def speed (γ : ℝ) := log 4 * γ^(4/5:ℝ)

theorem speed_pos (hg : 0 < γ) : 0 < speed γ :=
  mul_pos (Real.log_pos (by norm_num)) (by positivity)

theorem width_ge (hg : 0 < γ) {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hc : k ≤ cutoff γ r) (M : ℕ) : (M:ℝ)/r ≤ (width γ M k:ℝ)+1 := by
  have h1 : (k:ℝ) ≤ (γ*r)^(4/5:ℝ) :=
    (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num : (0:ℝ) ≤ 5/4)
  rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ γ*r),show (4/5:ℝ)*(5/4)=1 by norm_num,
    Real.rpow_one] at h2
  refine le_trans ?_ (Nat.lt_floor_add_one (γ*M / (k:ℝ)^(5/4:ℝ))).le
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc γ,mul_left_comm γ]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem loc_pow (hg : 0 < γ) {j y : Fin M} (h : j ≠ y) :
    loc γ y j ≤ (1/4:ℝ) ^ cutoff γ (sep j y) := by
  let N := cutoff γ (sep j y)
  let S := cutoff γ M
  have hn : N ≤ S := by
    apply Nat.floor_mono
    have hs : sep j y ≤ M := by have := sep_le j y; omega
    gcongr
  calc
    _ ≤ ∏ i ∈ range S, if i < N then (1/4:ℝ) else 1 := by
      unfold loc window
      refine prod_le_prod₀ (fun i _ => by unfold taper; positivity) ?_
      intro i _
      split
      next hi => exact taper_small h (width_ge hg (sep_pos h) (Nat.succ_pos _) hi M)
      next => exact taper_le _ _ _
    _ = _ := by
      rw [← prod_filter]
      have hf : (range S).filter (fun i => i < N) = range N := by
        ext; simp; omega
      rw [hf,prod_const,card_range]

theorem power_floor {x : ℝ} :
    (1/4:ℝ)^⌊x⌋₊ ≤ 4 * exp (-(log 4)*x) := by
  have h4 : exp (log 4) = 4 := Real.exp_log (by norm_num)
  have he : exp (-log 4) = 1/4 := by rw [exp_neg,h4,one_div]
  calc
    _ = exp ((⌊x⌋₊:ℝ) * -log 4) := by rw [exp_nat_mul,he]
    _ ≤ exp (log 4 + -(log 4)*x) := by
      rw [Real.exp_le_exp]
      linarith [mul_lt_mul_of_pos_left (Nat.lt_floor_add_one x) (log_pos (by norm_num : (1:ℝ)<4))]
    _ = _ := by rw [exp_add,h4]

theorem loc_decay (hg : 0 < γ) {j y : Fin M} (h : j ≠ y) :
    loc γ y j ≤ 4 * exp (-speed γ * (sep j y:ℝ)^(4/5:ℝ)) := by
  apply (loc_pow hg h).trans
  unfold cutoff
  apply power_floor.trans
  rw [Real.mul_rpow hg.le (by positivity),speed,neg_mul,neg_mul,mul_assoc]

end Mimics.Quad

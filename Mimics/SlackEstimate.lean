module

public import Mimics.SlackCost

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar


variable {M D : ℕ} {w v : Fin M → ℝ} {ε : ℝ}

theorem loss_upper (i : Fin M) (hw : ∀ j, 0 ≤ w j)
    (hn : ∑ j, w j = 1) (hi : w i = 1-ε) : ∑ j, w j * loss i j ≤ 2*ε := by
  calc
    _ ≤ ∑ j : Fin M, (2 * w j - if j = i then 2*w i else 0) := by
      apply sum_le_sum
      intro j _
      by_cases he : j = i
      · subst j; simp [loss_self]
      · rw [ite_eq_right he,sub_zero,mul_comm 2]
        exact mul_le_mul_of_nonneg_left (loss_bounds i j).2 (hw j)
    _ = _ := by rw [sum_sub_distrib,← mul_sum,hn];simp [hi];ring

theorem loss_lower {i : Fin M} {T : Finset (Fin M)} (hi : i ∉ T) (hv : ∀ j, 0 ≤ v j) :
    (∑ j ∈ T, v j) * (1 - cos (2*π/M)) ≤ ∑ j, v j * loss i j := by
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun j _ _ => mul_nonneg (hv j) (loss_bounds i j).1))
  apply sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (loss_floor (fun e => hi (e ▸ hj))) (hv j)

theorem loss_transfer {i : Fin M} {T : Finset (Fin M)} (hm : 2 ≤ M) (hd : 1 ≤ D)
    (hi : i ∉ T) (hw : ∀ j, 0 ≤ w j) (hn : ∑ j, w j = 1)
    (hp : w i = 1-ε) (he : 0 ≤ ε) (hv : ∀ j, 0 ≤ v j) (h : Match D w v) :
    (∑ j ∈ T, v j) ≤ 2*ε/(1-cos (2*π/M)) ∧
      2*ε/(1-cos (2*π/M)) ≤ (M:ℝ)^2 * ε / 4 := by
  have hx := cosine_floor hm
  have hh : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have ht : 0 < 8/(M:ℝ)^2 := by positivity
  refine ⟨(le_div_iff₀ (ht.trans_le hx)).mpr ?_,?_⟩
  · have hq := loss_lower hi hv
    rw [loss_match h hd] at hq
    exact hq.trans (loss_upper _ hw hn hp)
  · calc
      _ ≤ 2*ε/(8/(M:ℝ)^2) := div_le_div_of_nonneg_left (by positivity) ht hx
      _ = _ := by field_simp; ring

end Mimics.Scalar

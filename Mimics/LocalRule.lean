module

public import Mimics.LocalDelta

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t s n D : ℕ} {γ : ℝ}


open Labels
variable {C c β A : ℝ}

def modified (C c γ : ℝ) (T Y : Finset (Fin M)) (w Λ : Fin M → ℝ) (j : Fin M) :=
  w j + amount C c γ * changeAt γ T Y Λ j

theorem local_rule {T Y : Finset (Fin M)} {w Λ : Fin M → ℝ}
    (he : M%2=0) (hg : 0 < γ) (hC : 0 ≤ C) (hc : 0 < c)
    (hw : OnComplement T w) (hy : Y ⊆ T) (hΛ : ∀ y ∈ Y, 0 ≤ Λ y)
    (hd : Distort T Y w Λ C c)
    (hb : Y.Nonempty → 2*(D + modesUsed γ M (cutoff γ M)) < M - oddCount T) :
    let v := modified C c γ T Y w Λ
    (∀ j, 0 ≤ v j) ∧ Match D w v ∧ (∀ j ∉ T, w j / 2 ≤ v j) ∧
      ∀ y ∈ Y, amount C c γ * Λ y ≤ v y := by
  have hp := amount_pos C hc γ
  have hh (j : Fin M) (hj : j ∉ T) : w j / 2 ≤ modified C c γ T Y w Λ j := by
    have hw' := hw.2 j hj
    have h0 : 0 ≤ cost C c γ := by unfold cost; positivity
    have hu : |changeAt γ T Y Λ j| ≤ 4*(cost C c γ*w j) :=
      uniform_sum j Y (fun h => hj (hy h)) (fun y => bump γ T Λ y j)
        (mul_nonneg h0 hw'.le) (fun _ h => bump_bound hg hC hc hw hy hΛ hd h hj)
    rw [modified,amount,one_div,← sub_le_iff_le_add',le_inv_mul_iff₀ (by positivity)]
    linarith [(abs_le.mp hu).1]
  refine ⟨fun j => ?_,fun b h => ?_,hh,fun y h => ?_⟩
  · by_cases hj : j ∈ T
    · rw [modified,hw.1 _ hj,zero_add]
      exact mul_nonneg hp.le (sum_nonneg fun _ h => bump_nn he hy hΛ h hj)
    · exact (half_pos (hw.2 j hj)).le.trans (hh j hj)
  · rw [show modified C c γ T Y w Λ = (fun j => w j + amount C c γ * changeAt γ T Y Λ j)
          from rfl,sums_add,change_null he Λ hb b h,mul_zero,add_zero]
  · rw [modified,hw.1 _ (hy h),zero_add]
    exact mul_le_mul_of_nonneg_left (change_self he hy hΛ h) hp.le

theorem center_modes (hg : 0 < γ)
    (h : (D:ℝ) < (M:ℝ)/2 - β * M/2 - 5*γ*M) {T : Finset (Fin M)}
    (hy : (centers L t β A T).Nonempty) :
    2*(D + modesUsed γ M (cutoff γ M)) < M - oddCount T := by
  obtain ⟨y,hy⟩ := hy
  have hν := ((center_iff ..).mp hy).2.1
  have hh : (2:ℝ)*(D + (modesUsed γ M (cutoff γ M):ℝ)) + oddCount T < M := by
    linarith [budget hg.le M (cutoff γ M)]
  exact Nat.lt_sub_iff_add_lt.mpr (by exact_mod_cast hh)

theorem center_rule {H : ℕ} (he : M%2=0) (hg : 0 < γ) (hC : 0 ≤ C) (hc : 0 < c)
    (h : ((H+s-1:ℕ):ℝ) < (M:ℝ)/2 - β * M/2 - 5*γ*M)
    (x : Fin t → Fin M) (Λ : Fin M → ℝ) (hΛ : ∀ y, 0 ≤ Λ y)
    (hd : Distort (sitesOf x) (centers (t+s) t β A (sitesOf x)) (base x) Λ C c) :
    let Y := centers (t+s) t β A (sitesOf x)
    let v := modified C c γ (sitesOf x) Y (base x) Λ
    Rule H s x v ∧ (∀ j ∉ sitesOf x, base x j / 2 ≤ v j) ∧
    ∀ y ∈ Y, amount C c γ * Λ y ≤ v y := by
  have hy : centers (t+s) t β A (sitesOf x) ⊆ sitesOf x :=
    fun _ hj => ((center_iff ..).mp hj).1
  obtain ⟨hn,hb,ho,hu⟩ := local_rule he hg hC hc (base_off x) hy (fun y _ => hΛ y) hd
    (center_modes hg h)
  exact ⟨⟨hn,hb⟩,ho,hu⟩

end Mimics.Quad

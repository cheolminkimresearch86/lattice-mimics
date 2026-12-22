module

public import Mimics.GateSlope
public import Mimics.StartScore

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle Quad Labels
variable {M L : ℕ}
def kernel (i j : Fin M) := log ‖node i - node j‖
def action (T : Finset (Fin M)) := ∑ i ∈ T, ∑ j ∈ T, kernel i j
theorem symmK (i j : Fin M) : kernel i j = kernel j i := by
  rw [kernel,kernel,norm_sub_rev]
theorem diagK (i : Fin M) : kernel i i = 0 := by simp [kernel]
theorem action_alt (x : Fin L → Fin M) (hx : Function.Injective x) :
    exp (action (sitesOf x)) = ‖altDet x‖^2 := by
  let u (i j : Fin L) := if i < j then kernel (x i) (x j) else 0
  have he (i j) : kernel (x i) (x j) = u i j + u j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [u,h,not_lt.mpr h.le]
    · simp [h,u,diagK]
    · simp [u,h,not_lt.mpr h.le,symmK (x i) (x j)]
  have hf : action (sitesOf x) = (∑ i, ∑ j, u i j) + ∑ i, ∑ j, u i j := by
    simp only [action,sitesOf,sum_image hx.injOn,he,sum_add_distrib]
    congr 1; exact sum_comm
  rw [hf,exp_add,← sq]
  congr 1
  rw [alt_prod,norm_prod,exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [norm_prod,exp_sum]
  refine prod_congr rfl fun j _ => ?_
  unfold u
  split
  next h =>
    rw [symmK,kernel,exp_log]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (node_inj.ne (hx.ne h.ne')) )
  next => simp

theorem prob_action (hm : 0 < M) (hl : L ≤ M) (T : Finset (Fin M)) (ht : T.card = L) :
    prob M L T = exp (action T) / (M:ℝ)^L := by
  let e : Fin L ≃ T := (Fintype.equivOfCardEq (by simp [ht]))
  let x : Fin L → Fin M := fun i => e i
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  have he : sitesOf x = T := by
    ext i; simp only [sitesOf,mem_image,mem_univ,true_and]
    exact ⟨fun ⟨j,hj⟩ => hj ▸ (e j).property, fun hi =>
      ⟨e.symm ⟨i,hi⟩,by simp [x]⟩⟩
  have h := ordered_alt hm hl x
  rw [final_mass (grid_fixed hm hl),← action_alt x hx,he,← div_div] at h
  exact (div_left_inj₀ (by positivity : (L.factorial:ℝ) ≠ 0)).mp h

end Mimics.Cuts

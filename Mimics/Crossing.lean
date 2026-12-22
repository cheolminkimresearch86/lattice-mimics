module

public import Mimics.Threshold
public import Mimics.Sample

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Mimics.Gaps
variable {a : ℝ} {P : Measure Counts}

/-- A scalar representation independent of any choice of a reference measure. -/
def voidDet (n : ℕ) (x : ℝ) := (1 - Arc.block x (sites n)).det
def curve (x : ℝ) : ℝ := ∑' n : ℕ, (-1:ℝ)^n * voidDet (n+1) x

theorem voidDet_eq (hp : Sampled a P) (n : ℕ) : voidDet n a = V P n := by
  rw [V,vac_blank,blank_det hp _ (sites_inj _)]
  rfl

theorem curve_eq (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) :
    curve a = threshold P := by
  rw [threshold_alternating ha hp]
  exact tsum_congr fun n => congrArg ((-1:ℝ)^n * ·) (voidDet_eq hp _)

theorem voidDet_cont (n : ℕ) : Continuous (voidDet n) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Matrix.sub_apply, Arc.block, Matrix.of_apply, Kernel]
  fun_prop

theorem curve_cont {lo hi : ℝ} (hl : 0 < lo) (hh : hi < 1) :
    ContinuousOn curve (Icc lo hi) := by
  refine continuousOn_tsum (f := fun n x => (-1:ℝ)^n * voidDet (n+1) x)
    (fun n => (continuous_const.mul (voidDet_cont _)).continuousOn)
    (summable_geometric_of_lt_one (r := max 0 (1-lo)) (le_max_left _ _)
      (max_lt zero_lt_one (sub_lt_self _ hl))) ?_
  intro n x hx
  have h : x ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hx.1,hx.2.trans_lt hh⟩
  obtain ⟨Q,hq,_⟩ := reference x h
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, voidDet_eq hq,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ V Q _ from measureReal_nonneg)]
  have h0 : 0 ≤ 1-x := by linarith [h.2]
  exact (vac_le h hq (n+1)).trans ((pow_le_pow_of_le_one h0 (by linarith [h.1])
    (Nat.le_succ n)).trans (pow_le_pow_left₀ h0 ((sub_le_sub_left hx.1 1).trans
      (le_max_right _ _)) n))

theorem crossing_exists {B : ℝ} (hB : 0 < B) :
    ∃ a ∈ Ioo (0:ℝ) (1/(1+B)), ∃ P, Sampled a P ∧ 2*B*a + rho P = 1 := by
  let u := 1/(1+B)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1+B) = 1 := div_mul_cancel₀ _ (by positivity)
  have hx : u < 1 := by nlinarith
  have hl : u/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hr : u ∈ Ioo (0:ℝ) 1 := ⟨hu,hx⟩
  let f : ℝ → ℝ := fun x => x*B - curve x
  have hc : ContinuousOn f (Icc (u/2) u) :=
    (continuousOn_id.mul continuousOn_const).sub (curve_cont hl.1 hr.2)
  obtain ⟨L,hL,_⟩ := reference _ hl
  obtain ⟨R,hR,_⟩ := reference _ hr
  have hfl : f (u/2) < 0 := by
    dsimp only [f]
    rw [curve_eq hl hL,threshold]
    nlinarith [rho_lt hl hL]
  have hfr : 0 < f u := by
    dsimp only [f]
    rw [curve_eq hr hR]
    exact sub_pos.mpr (boundary hr hR he)
  obtain ⟨x,tx,fx⟩ := intermediate_value_Icc (by linarith : u/2 ≤ u) hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨hfl.le,hfr.le⟩)
  have ht : x ∈ Ioo (0:ℝ) 1 := ⟨hl.1.trans_le tx.1, tx.2.trans_lt hx⟩
  have hxu : x < u := lt_of_le_of_ne tx.2 (fun h => by rw [h] at fx; linarith)
  obtain ⟨Q,hq,_⟩ := reference _ ht
  refine ⟨x, ⟨ht.1,hxu⟩, Q, hq, ?_⟩
  dsimp only [f] at fx
  rw [curve_eq ht hq,threshold] at fx
  nlinarith

theorem subcritical_sample {B : ℝ} (ha : 0 < a) (hu : a < 1)
    (hp : Sampled a P) (hs : a*B < threshold P) :
    a*(1+B) < 1 ∧ ∀ θ ∈ Ico (0:ℝ) 1, Mimic B (fixed ha θ P) := by
  have hw : a*(1+B) < 1 := by nlinarith [threshold_lt ⟨ha,hu⟩ hp]
  exact ⟨hw,fun θ _ => sampled_mimic hp ha hw.le θ⟩

end Mimics.Gaps

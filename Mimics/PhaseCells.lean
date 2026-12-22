module

public import Mimics.PhaseErgodic

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}

open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}
variable {ha : 0 < a} {Q : Measure Counts} {η : Measure ℝ}

open Set
theorem site_volume (ha : 0 < a) {s : Set ℝ} (hs : MeasurableSet s) :
    (∑' j : ℤ, uniform ((fun θ => site a θ j) ⁻¹' s)) =
      ENNReal.ofReal a⁻¹ * volume s := by
  let W := (fun x => a * x) ⁻¹' s
  let U (j : ℤ) := W ∩ Ico (j:ℝ) (j+1)
  have hw : MeasurableSet W := hs.preimage (by fun_prop)
  have hu (j : ℤ) : uniform ((fun θ => site a θ j) ⁻¹' s) = volume (U j) := by
    rw [uniform,Measure.restrict_apply (hs.preimage (by unfold site; fun_prop)),
      ←measure_preimage_add volume (j:ℝ) (U j)]
    apply congrArg volume
    ext x
    simp only [U,W,Set.mem_preimage,Set.mem_inter_iff,Set.mem_Ico,site]
    constructor
    · rintro ⟨hx,hl,hr⟩
      exact ⟨hx,by linarith,by linarith⟩
    · rintro ⟨hx,hl,hr⟩
      exact ⟨hx,by linarith,by linarith⟩
  have hd : Pairwise (Function.onFun Disjoint U) := fun i j h =>
    Disjoint.mono inter_subset_right inter_subset_right (pairwise_disjoint_Ico_intCast ℝ h)
  simp_rw [hu]
  rw [←measure_iUnion hd (fun _ => hw.inter measurableSet_Ico)]
  unfold U W
  rw [←inter_iUnion,iUnion_Ico_intCast,inter_univ,volume_preimage_mul_left ha.ne',
    abs_of_pos (inv_pos.mpr ha)]

variable [IsProbabilityMeasure Q]

theorem slot_integral (hs : ∀ k, Q.map (shift k) = Q)
    (hc : ∀ᵐ N ∂Q, ∀ j, N j ≤ 2) (g : ℕ → ℕ) (j : ℤ) :
    (∫⁻ N, (g (N j) : ℝ≥0∞) ∂Q) = ENNReal.ofReal (∫ N, (g (N 0) : ℝ) ∂Q) := by
  have hm : Measurable (shift j) := Measurable.of_eval fun k => measurable_pi_apply (k+j)
  have hg : Measurable (fun N : Counts => (g (N 0):ℝ)) :=
    (measurable_of_countable (fun k => (g k:ℝ))).comp (measurable_pi_apply 0)
  have hi : Integrable (fun N : Counts => (g (N 0):ℝ)) Q := by
    refine (integrable_const ((g 0:ℝ)+g 1+g 2)).mono' hg.aestronglyMeasurable ?_
    filter_upwards [hc] with N hN
    have hn := hN 0
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    interval_cases N 0 <;> linarith [Nat.cast_nonneg (α:=ℝ) (g 0),
      Nat.cast_nonneg (α:=ℝ) (g 1),Nat.cast_nonneg (α:=ℝ) (g 2)]
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Nat.cast_nonneg _)]
  have ht := lintegral_map (μ:=Q) hg.ennreal_ofReal hm
  rw [hs] at ht
  simpa only [shift,zero_add,ENNReal.ofReal_natCast] using ht.symm

end Mimics.Quad

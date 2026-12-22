module

public import Mimics.AllPairs

@[expose] public section
noncomputable section
namespace Mimics.Stable
open Finset Mimics.Cover Mimics.Thin
open scoped ComplexConjugate Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]

variable {w : Weight ι} {L t : ℕ}

theorem layer_norm (hw : Fixed w t) : mass w (layer ι t) = 1 := by
  rw [← hw.norm]
  exact sum_subset (subset_univ _) fun T _ => on_layer hw T

theorem layer_average (hw : Fixed w t) (f : Weight ι) :
    avg w (layer ι t) f = ∑ S, w S * f S := by
  rw [avg,layer_norm hw,div_one]
  exact sum_subset (subset_univ _) fun T _ h => by simp [on_layer hw T h]

theorem upper_mgf (hw : Fixed w t) (hu : Upper w) {f : Weight ι} {c : ι → ℝ}
    (hf : Osc c f) (v : ℝ) :
    (∑ S, w S * Real.exp (v*f S)) ≤
      Real.exp (v*(∑ S, w S * f S) + v^2*(∑ j,c j^2)/2) := by
  have h := fixed_mgf (r := t) hw.nn (regular_pairs w) (regular_layer hw hu)
    (fun _ h => (mem_filter.mp h).2) (by rw [layer_norm hw];norm_num) hf v
  rw [layer_average hw, layer_norm hw, one_mul] at h
  rw [← layer_average hw (fun T => Real.exp (v*f T)),avg,layer_norm hw,div_one]
  exact h

theorem upper_tail (hw : Fixed w t) (hs : Upper w) {f : Weight ι} {c : ι → ℝ}
    (hf : Osc c f) (h : 0 < ∑ j,c j^2) {u : ℝ} (hu : 0 < u) :
    (∑ S with u < |f S - ∑ T, w T * f T|,w S) ≤
      2 * Real.exp (-(u^2)/(2 * ∑ j,c j^2)) := by
  have ht := chernoff (s := univ) (f := f) (m := ∑ T, w T * f T)
    hw.nn (fun v => by rw [mass,hw.norm,one_mul]; exact upper_mgf hw hs hf v) h hu
  rw [show mass w univ = 1 from hw.norm, one_mul] at ht
  exact ht

theorem subsample_tail (hw : Fixed w L) (ht : t ≤ L) (hs : Upper w)
    {f : Weight ι} {c : ι → ℝ} (hf : Osc c f) (h : 0 < ∑ j,c j^2) {u : ℝ} (hu : 0 < u) :
    (∑ S with u < |f S - ∑ T, subsample w t T * f T|,subsample w t S) ≤
      2 * Real.exp (-(u^2)/(2 * ∑ j,c j^2)) :=
  upper_tail (fixed_subsample hw ht) (upper_subsample hw ht hs) hf h hu

theorem fixed_zero (hw : Fixed w t) {f : Weight ι} {c : ι → ℝ}
    (hf : Osc c f) (h : ∑ j,c j^2 = 0) (T : Finset ι) :
    f T = ∑ S, w S * f S := by
  simp_rw [zero_variance hf h]
  rw [← sum_mul,hw.norm,one_mul]

end Mimics.Stable

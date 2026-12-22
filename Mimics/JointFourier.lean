module

public import Mimics.SplitVolume

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {r : ℕ}
def oscill (x ξ : Coordinates r) : ℂ :=
  Complex.exp (((-2 * Real.pi * ∑ i, x i * ξ i : ℝ) : ℂ) * Complex.I)

theorem split_oscill (x ξ : Coordinates (r+r)) :
    oscill x ξ = oscill (front x) (front ξ) * conj (oscill (back x) (-back ξ)) := by
  have h : ∑ i, x i * ξ i = ∑ i, front x i * front ξ i + ∑ i, back x i * back ξ i := by
    rw [← (finSumFinEquiv (m := r) (n := r)).sum_comp (fun i => x i * ξ i),
      Fintype.sum_sum_type]
    rfl
  unfold oscill
  rw [h,← Complex.exp_conj,← Complex.exp_add]
  simp only [Pi.neg_apply,mul_neg,sum_neg_distrib,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem joint_transform (F : SchwartzMap (Coordinates r) ℂ) (t u : ℝ)
    (ξ : Coordinates (r+r)) :
    fourier (jointTest F t u) ξ =
      fourier (translated F (fun _ => t)) (front ξ) *
      conj (fourier (translated F (fun _ => u)) (-back ξ)) := by
  let f (x : Coordinates r) := F (shift x t) * oscill x (front ξ)
  let g (y : Coordinates r) := F (shift y u) * oscill y (-back ξ)
  change (∫ x, joint F t u x * oscill x ξ) = (∫ x, f x) * conj (∫ y, g y)
  rw [← integral_conj,← integral_split f (fun y => conj (g y))]
  apply integral_congr_ae
  filter_upwards with x
  rw [split_oscill,joint]
  simp only [f,g,map_mul]
  ring

theorem joint_box {B : ℝ} {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F)
    (t u : ℝ) : Box B (jointTest F t u) := by
  let A := tsupport (fourier (translated F (fun _ => t)))
  let D := tsupport (fourier (translated F (fun _ => u)))
  have ht := translated_box hf (fun _ => t)
  have hu := translated_box hf (fun _ => u)
  let S := (splitLin r) ⁻¹' (A ×ˢ ((fun y => -y) '' D))
  have hc : IsCompact S :=
    (splitLin r).toHomeomorph.isCompact_preimage.mpr (ht.1.prod (hu.1.image continuous_neg))
  have hs : tsupport (fourier (jointTest F t u)) ⊆ S := by
    apply closure_minimal _ hc.isClosed
    intro ξ h
    have h' : fourier (jointTest F t u) ξ ≠ 0 := h
    rw [joint_transform] at h'
    have ha := left_ne_zero_of_mul h'
    have hd := right_ne_zero_of_mul h'
    exact ⟨subset_tsupport _ ha,-back ξ,subset_tsupport _ (fun he => hd (by rw [he,map_zero])),
      neg_neg _⟩
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs,?_⟩
  intro ξ h
  have h1 : front ξ ∈ A := (hs h).1
  have h2 : back ξ ∈ (fun y => -y) '' D := (hs h).2
  obtain ⟨y,hy,he⟩ := h2
  refine Fin.addCases (fun i => ht.2 _ h1 i) ?_
  intro i
  change |back ξ i| < B
  rw [← he]
  change |-y i| < B
  rw [abs_neg]
  exact hu.2 _ hy i

end Mimics.Alignment

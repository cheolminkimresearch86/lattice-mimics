module

public import Mimics.BatchBand

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
open Work2 Work2.Cutoffs
open scoped FourierTransform ContDiff
variable {a d B θ : ℝ} {u : ℝ → ℂ} {f : SchwartzMap ℝ ℂ}


theorem shift_width (h : Hole.Width d u) (b : ℝ) :
    Hole.Width d (fun x => u (x+b)) := by
  obtain ⟨f,hf,ht⟩ := h
  let g := SchwartzMap.compCLMOfAntilipschitz ℂ (temperate_add_right b)
    (isometry_add_right b).antilipschitzWith f
  have hg (x) : g x = f (x+b) := rfl
  refine ⟨g,fun x => (hg x).trans (hf _),fun ξ hξ => ?_⟩
  have he : (𝓕 g) ξ = modulation ξ b * (𝓕 f) ξ := by
    rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_eq',Real.fourier_eq',
      ←integral_const_mul,←integral_add_right_eq_self (fun x : ℝ => modulation ξ b *
        (Complex.exp (((-2*Real.pi*inner ℝ x ξ:ℝ):ℂ)*Complex.I) • f x)) b]
    apply integral_congr_ae
    filter_upwards with x
    simp only [hg,modulation,RCLike.inner_apply,conj_trivial,smul_eq_mul,←mul_assoc,←Complex.exp_add]
    congr 2;push_cast;ring
  rw [he,ht ξ hξ,mul_zero]

theorem BandSeq.translate {G : ℤ → ℝ} (h : BandSeq a 0 B G) (θ : ℝ) (i : ℤ) :
    BandSeq a θ B (fun j => G (j-i)) := by
  obtain ⟨d,hd,u,hu,h⟩ := h.realize
  refine trace_width (shift_width (h d le_rfl) (-a*(θ+i))) (fun j => ?_) hd
  rw [←hu,show site a θ j + -a*(θ+i) = site a 0 (j-i) by unfold site;push_cast;ring]

theorem BandSeq.sum {G : ℤ → ℤ → ℝ} (S : Finset ℤ) (h : ∀ i, BandSeq a θ B (G i))
    : BandSeq a θ B (fun j => ∑ i ∈ S, G i j) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simpa using (h 0).scale 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

end Mimics.Pattern

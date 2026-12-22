module

public import Mimics.HoleWitness

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
open Work2 Real
open scoped FourierTransform
open Work2.W8 Set
variable {B a b : ℝ}

theorem unpack {R : ℝ} {g : ℝ → ℝ} (h : Width R (fun x => (g x : ℂ))) :
    ∃ f : SchwartzMap ℝ ℂ, (∀ x, f x = (g x : ℂ)) ∧
      tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-R) R ∧ Integrable g := by
  obtain ⟨f,hf,hs⟩ := h
  refine ⟨f,hf,?_,?_⟩
  · rw [← SchwartzMap.fourier_coe]
    apply closure_minimal _ isClosed_Icc
    intro x hx
    exact abs_le.mp (le_of_not_gt fun ht => hx (hs x ht))
  · simpa only [hf,Complex.ofReal_re] using (show Integrable (fun x => (f x).re) from f.integrable.re)

theorem negative_order (p : Split B (b-a)) :
    ∃ e R : ℝ, R < B ∧ Width R (fun x => (p.g e x : ℂ)) ∧
      ∃ r : ℕ, 0 < r ∧ (target (p.g e) r).re < 0 := by
  obtain ⟨e,he,ht,hn⟩ := p.choose
  have h := p.g_band he
  obtain ⟨_,_,_,hi⟩ := unpack h
  refine ⟨e,_,ht,h,?_⟩
  by_contra! hbad
  exact hn.not_ge (compression_sign hi hbad p.u_mem)

theorem negative_test (hb : 0 < B) (hl : 1/(1+B) < b-a) :
    ∃ r : ℕ, 0 < r ∧ ∃ F : SchwartzMap (Coordinates r) ℂ, Box B F ∧
      (∫ x, F x * (sineDensity x : ℂ)).re < 0 ∧
      ∀ x : Coordinates r, (∀ i, x i ∉ Ioo a b) → 0 ≤ (F x).re := by
  obtain ⟨p⟩ := split_exists hb hl
  obtain ⟨e,R,hr,hw,(_|n),hn,ht⟩ := negative_order (a := a) (b := b) p
  · omega
  obtain ⟨f,hf,hb',_⟩ := unpack hw
  let t := -a - p.margin
  refine ⟨n+1,by omega,translated (cellTensor f n) (fun _ => t),
    translated_box (tensor_box _ hb' n hr) _,?_,?_⟩
  · rw [reference_translate]
    simpa only [cellTensor_apply,hf,target,pack] using ht
  · intro x hx
    simp only [translated_apply,cellTensor_apply,Pi.add_apply,hf,← Complex.ofReal_prod,
      Complex.ofReal_re]
    refine prod_nonneg fun i _ => p.g_off e _ ?_
    intro hy
    apply hx i
    change -p.margin < x i + t ∧ x i + t < p.s + p.margin at hy
    unfold t Split.margin at hy
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩


end Mimics.Hole

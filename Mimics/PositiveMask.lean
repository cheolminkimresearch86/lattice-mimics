module

public import Mimics.GreenSymbol
public import Mimics.GreenPositive

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
open Work2 Work2.Cutoffs
open scoped FourierTransform ContDiff
variable {a d B θ : ℝ} {u : ℝ → ℂ} {f : SchwartzMap ℝ ℂ}


open Work2.W8

theorem BandSeq.summable {G : ℤ → ℝ} (h : BandSeq a θ B G) (ha : 0 < a) :
    Summable G := by
  obtain ⟨f,hf,_⟩ := h
  have he : Function.Injective (fun i : ℤ => fun _ : Fin 1 => i) :=
    fun _ _ h => congrFun h 0
  have h' := (Sampling.summable_grid ha θ (cellTensor f 0)).comp_injective he
  have hh := Complex.reCLM.hasSum h'.hasSum
  simpa [Function.comp_def,cellTensor_apply,Sampling.loc,hf] using hh.summable

theorem BandSeq.sixth {G : ℤ → ℝ} (h : BandSeq a θ B G) (ha : 0 < a) :
    Summable (fun i : ℤ => |(i:ℝ)|^6 * G i) := by
  convert (((h.tilted ha 0).tilted ha 0).tilted ha 0).summable ha using 1
  funext i
  rw [show |(i:ℝ)|^6 = (i:ℝ)^6 from Even.pow_abs (by decide) _]
  unfold tilt
  push_cast;ring

theorem positive_seed (a : ℝ) (hB : 0 < B) :
    ∃ G : ℤ → ℝ, BandSeq a 0 B G ∧ ∀ j, 0 < G j := by
  obtain ⟨_,g,_⟩ := envelope_exists hB 1
  have h := g.band
  rw [←SchwartzMap.fourier_coe] at h
  obtain ⟨f,hf,he⟩ := green_kernel (d:=g.d) (g:=g.f) a fun t ht => by
    by_contra hn
    exact ht.not_ge (abs_le.mpr (h (subset_tsupport _ hn)))
  let v (j : ℤ) := f (site a 0 j)
  let w (j : ℤ) := g.w (site a 0 j)
  have h1 (j : ℤ) : 3*v j - v (j+1) - v (j-1) = (w j:ℂ) := by
    unfold v w
    rw [←g.eq,←he,show site a 0 (j+1) = site a 0 j+a by unfold site;push_cast;ring,
      show site a 0 (j-1) = site a 0 j+ -a by unfold site;push_cast;ring]
  have h0 : 0 < w 0 := lt_of_lt_of_le zero_lt_one (g.cover _ (by simp [site]))
  obtain ⟨hn,ht⟩ := positive_trace (fun j => f.norm_le_seminorm ℝ (site a 0 j)) h1
    (fun j => g.nn _) h0
  exact ⟨_,trace_width (d:=g.d) (u:=f) ⟨f,fun _ => rfl,hf⟩ ht g.strict,hn⟩

structure Mask (a B : ℝ) where
  p : ℤ → ℝ
  band : BandSeq a 0 B p
  pos : ∀ j, 0 < p j
  norm : HasSum p 1

theorem mask_exists (ha : 0 < a) (hB : 0 < B) : Nonempty (Mask a B) := by
  obtain ⟨G,hg,hp⟩ := positive_seed a hB
  have hs := hg.summable ha
  have ht := (hp 0).trans_le (hs.le_tsum 0 (fun i _ => (hp i).le))
  exact ⟨⟨_,hg.scale (∑' i, G i)⁻¹,fun j => mul_pos (inv_pos.mpr ht) (hp j),
    by simpa [ht.ne'] using hs.hasSum.mul_left (∑' i, G i)⁻¹⟩⟩

end Mimics.Pattern

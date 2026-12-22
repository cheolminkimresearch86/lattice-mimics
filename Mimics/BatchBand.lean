module

public import Mimics.BatchLimit
public import Mimics.HoleBandwidth

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {T : Finset Slot} {χ : ℤ → ℝ}

open Work2.Model.Config
variable {N : Counts} {r : ℕ} {F U : ℤ → ℝ} {θ : ℝ}

open scoped FourierTransform

theorem trace_width {d : ℝ} {u : ℝ → ℂ}
    (hw : Hole.Width d u) (he : ∀ i, u (site a θ i) = (F i:ℂ)) (hd : d < B) :
    BandSeq a θ B F := by
  obtain ⟨f,hf,ht⟩ := hw
  refine ⟨f,fun j => (hf _).trans (he j),d,hd,?_⟩
  rw [←SchwartzMap.fourier_coe]
  apply closure_minimal _ isClosed_Icc
  exact fun x hx => abs_le.mp (le_of_not_gt fun h => hx (ht x h))

theorem BandSeq.realize (hf : BandSeq a θ B F) :
    ∃ d < B, ∃ u, (∀ i, u (site a θ i) = (F i:ℂ)) ∧ ∀ R, d ≤ R → Hole.Width R u := by
  obtain ⟨f,h,d,hd,ht⟩ := hf
  rw [← SchwartzMap.fourier_coe] at ht
  refine ⟨d,hd,_,h,fun R hr => ⟨f,fun _ => rfl,fun x hx => ?_⟩⟩
  by_contra hn
  exact (hr.trans_lt hx).not_ge (abs_le.mpr (ht (subset_tsupport _ hn)))

theorem BandSeq.scale (hf : BandSeq a θ B F) (z : ℝ) :
    BandSeq a θ B (fun i => z * F i) := by
  obtain ⟨d,hd,u,hu,hw⟩ := hf.realize
  exact trace_width ((hw d le_rfl).scale z) (fun i => by simp [hu]) hd

theorem BandSeq.sub (hf : BandSeq a θ B F) (hg : BandSeq a θ B U) :
    BandSeq a θ B (fun i => F i - U i) := by
  obtain ⟨d,hd,u,hu,hw⟩ := hf.realize
  obtain ⟨e,he,v,hv,ht⟩ := hg.realize
  exact trace_width ((hw _ (le_max_left d e)).sub (ht _ (le_max_right d e)))
    (fun i => by simp [hu,hv]) (max_lt hd he)

theorem BandSeq.add (hf : BandSeq a θ B F) (hg : BandSeq a θ B U) :
    BandSeq a θ B (fun i => F i + U i) := by simpa using hf.sub (hg.scale (-1))

theorem BandSeq.linear (hf : BandSeq a θ B F) (ha : 0 < a) (j : ℤ) :
    BandSeq a θ B (fun y => F y * ((j:ℝ) - y)) := by
  obtain ⟨d,hd,u,hu,hw⟩ := hf.realize
  have w := hw d le_rfl
  refine trace_width ((w.scale ((j:ℂ)+θ)).sub (w.coord.scale (a:ℂ)⁻¹)) (fun i => ?_) hd
  rw [hu]
  simp only [site]
  push_cast
  have h : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp
  ring

theorem BandSeq.tilted (hf : BandSeq a θ B F) (ha : 0 < a) (j : ℤ) :
    BandSeq a θ B (tilt j F) := by
  unfold tilt
  simpa only [pow_two,mul_assoc] using (hf.linear ha j).linear ha j

end Mimics.Pattern

module

public import Mimics.Chord

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
namespace Mimics.Bounds
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {X : Ω → ℝ} {a b : ℝ}

theorem mean_mem (hm : AEMeasurable X μ) (hx : ∀ᵐ x ∂μ, X x ∈ Icc a b) :
    (∫ x, X x ∂μ) ∈ Icc a b := by
  have hi := bounded_int hm hx
  constructor
  · simpa using integral_mono_ae (integrable_const a) hi (hx.mono fun _ h => h.1)
  · simpa using integral_mono_ae hi (integrable_const b) (hx.mono fun _ h => h.2)

theorem bounded_mgf (hm : AEMeasurable X μ) (hx : ∀ᵐ x ∂μ, X x ∈ Icc a b) (u : ℝ) :
    (∫ x, exp (u*X x) ∂μ) ≤ exp (u*(∫ x, X x ∂μ) + u^2*((b-a)/2)^2/2) := by
  have hc := mean_mem hm hx
  rcases (le_trans hc.1 hc.2).eq_or_lt with rfl|hab
  · have h : X =ᵐ[μ] fun _ => a := hx.mono fun _ h => le_antisymm h.2 h.1
    have he : (fun x => exp (u*X x)) =ᵐ[μ] fun _ => exp (u*a) :=
      h.mono fun _ hh => congrArg (fun z => exp (u*z)) hh
    rw [integral_congr_ae he, integral_congr_ae h]
    simp
  have hi := bounded_int hm hx
  let p (x : Ω) := (b-X x)/(b-a)
  let q (x : Ω) := (X x-a)/(b-a)
  have hp : Integrable p μ := ((integrable_const b).sub hi).div_const _
  have hq : Integrable q μ := (hi.sub (integrable_const a)).div_const _
  refine le_trans (b := ∫ x, p x * exp (u*a) + q x * exp (u*b) ∂μ)
    (integral_mono_ae (exp_int hm hx u) ((hp.mul_const _).add (hq.mul_const _))
      (hx.mono fun _ h => chord hab h u)) ?_
  rw [integral_add (hp.mul_const _) (hq.mul_const _),integral_mul_const,integral_mul_const]
  unfold p q
  rw [integral_div,integral_div,integral_sub (integrable_const _) hi,
    integral_sub hi (integrable_const _)]
  simpa using endpoint_mgf hab hc u

end Mimics.Bounds

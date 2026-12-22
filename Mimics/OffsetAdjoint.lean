module

public import Mimics.OffsetCommute
public import Mimics.OffsetPairing

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {f g : ℝ → ℝ}

theorem link_eval (hν : OnUnit ν) (hf : Regular f) (hg : Regular g) (s : ℝ) (k : ℕ) :
    (∫ p, linked s k f g p ∂(volume.prod ν)) = ∫ x, moment ν s k f x * g x := by
  simpa using paired hν hf hg s k (continuous_const (y := (1:ℝ))) (C := 1) (fun _ => by simp)

theorem moment_adjoint (hν : OnUnit ν) (hf : Regular f) (hg : Regular g) (s : ℝ) (k : ℕ) :
    (∫ x, moment ν s k f x * g x) = ∫ x, moment ν (-s) k g x * f x := by
  rw [← link_eval hν hf hg]
  simpa using paired_shift hν hf hg s k (continuous_const (y := (1:ℝ))) (C := 1) (fun _ => by simp)

theorem moment_reverse (hν : OnUnit ν) (hf : Regular f) {s : ℝ} {k : ℕ}
    (hz : ∀ x, moment ν s k f x = 0) (x : ℝ) : moment ν (-s) k f x = 0 := by
  have hg := moment_regular hν hf (-s) k
  refine moment_zero hg ?_ x
  rw [moment_adjoint hν hf hg,neg_neg]
  simp only [moment_vanish hν hf hz,zero_mul,integral_zero]

end Mimics.Alignment

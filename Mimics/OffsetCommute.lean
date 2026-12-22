module

public import Mimics.OffsetAverage

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {f g : ℝ → ℝ}

theorem moment_comm (hν : OnUnit ν) (hf : Regular f) (s t : ℝ) (k n : ℕ) (x : ℝ) :
    moment ν s k (moment ν t n f) x = moment ν t n (moment ν s k f) x := by
  unfold moment
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (unit_prod_int hν (by have := hf.cont;unfold Function.uncurry;fun_prop))]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with z
  rw [show x+s*z+t*y = x+t*y+s*z by ring]
  ring

theorem moment_vanish (hν : OnUnit ν) (hf : Regular f) {s : ℝ} {k : ℕ}
    (hz : ∀ x, moment ν s k f x = 0) (t : ℝ) (n : ℕ) (x : ℝ) :
    moment ν s k (moment ν t n f) x = 0 := by
  rw [moment_comm hν hf]
  rw [moment]
  simp [hz]

end Mimics.Alignment

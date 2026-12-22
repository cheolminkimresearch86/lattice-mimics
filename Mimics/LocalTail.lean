module

public import Mimics.BlockLimit

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]
open Binary Mimics.Cycle Filter Topology MeasureTheory
variable [Fintype ι] {a : ℝ} {P : Measure Counts} {s : ι → ℤ}

omit [DecidableEq ι] in
theorem local_mass (hp : Sampled a P) (s : ι → ℤ) : mass (localLaw P s) univ = 1 := by
  let _ := hp.1
  simpa [mass] using (integral_local (P := P) s (fun _ => 1)).symm

theorem local_tail (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P)
    (hs : Function.Injective s) {c : ι → ℝ} {f : Weight ι} (hf : Osc c f)
    (hv : 0 < ∑ j,c j^2) {u : ℝ} (hu : 0 < u) :
    P.real {N | u < |f (observe s N) - ∫ X, f (observe s X) ∂P|} ≤
      2 * Real.exp (-(u^2)/(2 * ∑ j,c j^2)) := by
  let _ := hp.1
  rw [integral_local, outside_event]
  have hw (T : Finset ι) : 0 ≤ localLaw P s T := measureReal_nonneg
  have ht := chernoff (f := f) (s := univ) (m := ∑ T, localLaw P s T * f T)
    hw (fun t => by rw [local_mass hp,one_mul]; exact local_mgf ha hp hs hf t) hv hu
  rw [local_mass hp,one_mul] at ht
  exact ht

theorem local_zero (hp : Sampled a P) (s : ι → ℤ) {c : ι → ℝ} {f : Weight ι}
    (hf : Osc c f) (hv : ∑ j,c j^2 = 0) (N : Counts) :
    f (observe s N) = ∫ X, f (observe s X) ∂P := by
  let _ := hp.1
  simp [zero_variance hf hv]

end Mimics.Cover

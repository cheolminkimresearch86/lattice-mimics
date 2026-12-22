module

public import Mimics.RateOrder
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
namespace Mimics.Cert

def alt (f : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, (-1:ℝ)^i * f i

theorem between {f : ℕ → ℝ} {z : ℝ} (hf : Antitone f)
    (hs : HasSum (fun i => (-1:ℝ)^i * f i) z) (n : ℕ) :
    alt f (2*n) ≤ z ∧ z ≤ alt f (2*n+1) :=
  ⟨hf.alternating_series_le_tendsto hs.tendsto_sum_nat n,
    hf.tendsto_le_alternating_series hs.tendsto_sum_nat n⟩

theorem alt_step (f : ℕ → ℝ) (m : ℕ) :
    alt f (m+1) = alt f m + (-1:ℝ)^m * f m := sum_range_succ _ _

theorem even_error {f : ℕ → ℝ} {z : ℝ} (hf : Antitone f)
    (hs : HasSum (fun i => (-1:ℝ)^i * f i) z) (n : ℕ) :
    |z - alt f (2*n)| ≤ f (2*n) := by
  obtain ⟨hl,hu⟩ := between hf hs n
  rw [alt_step,show (-1:ℝ)^(2*n)=1 by simp,one_mul] at hu
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

theorem odd_error {f : ℕ → ℝ} {z : ℝ} (hf : Antitone f)
    (hs : HasSum (fun i => (-1:ℝ)^i * f i) z) (n : ℕ) :
    |z - alt f (2*n+1)| ≤ f (2*n+1) := by
  have hl := (between hf hs (n+1)).1
  have hu := (between hf hs n).2
  rw [show 2*(n+1)=2*n+1+1 by omega,alt_step,show (-1:ℝ)^(2*n+1) = -1 by simp [pow_succ]] at hl
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith

open Gaps in
theorem vacancy {a : ℝ} {P : Measure Counts} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : Sampled a P) :
    alt (fun i => voidDet (i+1) a) 22 ≤ threshold P ∧
    threshold P ≤ alt (fun i => voidDet (i+1) a) 21 := by
  let _ := hp.1
  let f := fun i => voidDet (i+1) a
  have hm : Antitone f := by
    intro i j hij
    dsimp [f]
    rw [voidDet_eq hp,voidDet_eq hp]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx t ht hti
    exact hx t ht (by omega)
  have hs : Summable f := by
    simp only [f, voidDet_eq hp]
    exact (summable_nat_add_iff 1).mpr (vac_summable ha hp)
  have h : HasSum (fun i => (-1:ℝ)^i * f i) (threshold P) := by
    rw [← curve_eq ha hp]
    exact hs.alternating.hasSum
  exact ⟨(between hm h 11).1,(between hm h 10).2⟩

end Mimics.Cert

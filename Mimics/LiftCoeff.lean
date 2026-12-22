module

public import Mimics.BoundedGrid

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}

open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}

open Labels

def rolled (hm : 0 < M) (j : Fin M) (u : Sites r) := fun i => Thin.rotation hm (u i) j

def gridCoeff (hm : 0 < M) (w : (Fin L → Fin M) → ℝ) (u : Sites r) :=
  ∑ p : Marked M L, share w p * choices p.1 (rolled hm p.2 u)

def coefficient (u : Sites r) (μ : ProbabilityMeasure Path3) :=
  ∫ X, (multiplicity (readPath X) u : ℝ) ∂(μ : Measure Path3)

theorem coeff_cont (u : Sites r) : Continuous (coefficient u) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,(mult_cont u).comp read_cont⟩ : ContinuousMap Path3 ℝ)

theorem approx_coeff (h : StrongCircle M L H c w) (u : Sites r)
    (hu : ∀ i k, |(u i:ℝ)-u k| < M) :
    coefficient u (approx h) = gridCoeff h.grid w u := by
  rw [coefficient,mix_integral,gridCoeff]
  refine sum_congr rfl fun ⟨z,j⟩ _ => ?_
  by_cases hz : w z = 0
  · simp [share,hz]
  rw [smul_eq_mul,←mult_lift h hz _ _ hu]; rfl

theorem coeff_cap (hm : 0 < M) (hn : ∀ z, 0 ≤ w z) (ht : ∑ z, w z = 1)
    (hc : ∀ z, w z ≠ 0 → ∀ j, occ z j ≤ 2) (u : Sites r) :
    ‖gridCoeff hm w u‖ ≤ (2:ℝ)^r := by
  have hg : (M:ℝ) ≠ 0 := by positivity
  have he : ∑ p, share w p = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [share,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hg,ht]
  have hh (p : Marked M L) : 0 ≤ share w p := div_nonneg (hn _) (Nat.cast_nonneg _)
  rw [gridCoeff,Real.norm_of_nonneg (sum_nonneg (fun p _ => mul_nonneg (hh p) (Nat.cast_nonneg _)))]
  calc
    _ ≤ ∑ p, share w p * (2:ℝ)^r := by
      refine sum_le_sum fun p _ => ?_
      by_cases hz : w p.1 = 0
      · simp [share,hz]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast choices_cap (hc _ hz) (rolled hm p.2 u))
        (hh p)
    _ = _ := by rw [← sum_mul,he,one_mul]

theorem grows_size {l : ℕ → ℕ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (h : Tendsto l atTop atTop) : Tendsto (fun n => size a (l n)) atTop atTop :=
  tendsto_atTop_mono (fun n => by
    by_cases hn : l n = 0
    · rw [hn];exact Nat.zero_le _
    · exact (large_grid ha (Nat.pos_of_ne_zero hn)).le) h

theorem coeff_tendsto {l m : ℕ → ℕ} {W : ∀ i, (Fin (l i) → Fin (m i)) → ℝ}
    {h : ∀ i, StrongCircle (m i) (l i) (band B (l i)) c (W i)}
    {μ : ProbabilityMeasure Path3} (hm : Tendsto m atTop atTop)
    (ht : Tendsto (fun i => approx (h i)) atTop (𝓝 μ)) (u : Sites r) :
    Tendsto (fun i => gridCoeff (h i).grid (W i) u) atTop (𝓝 (coefficient u μ)) := by
  have hs : Tendsto (fun n => (m n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hb : ∀ᶠ n in atTop, ∀ i j, |(u i:ℝ) - u j| < (m n:ℝ) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      hs.eventually (eventually_gt_atTop _)
  apply (((coeff_cont u).tendsto _).comp ht).congr'
  exact hb.mono fun _ h' => approx_coeff _ _ h'

end Mimics.Quad

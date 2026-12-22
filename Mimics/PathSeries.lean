module

public import Mimics.LiftBalance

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

theorem read_emb : MeasurableEmbedding readPath :=
  (read_cont.isClosedEmbedding (by
    intro X Y h;funext i;exact Fin.ext (congrFun h i))).measurableEmbedding

def singleTerm (a θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ) (u : Sites r) (X : Path3) :=
  (multiplicity (readPath X) u:ℂ) * F (Sampling.loc a θ u)

def pathTest (ha : 0 < a) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ) (X : Path3) :=
  (grid ha θ (readPath X)).factorialSum F

theorem term_cont (a θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ) (u : Sites r) :
    Continuous (singleTerm a θ F u) := by
  have h := (Complex.continuous_ofReal.comp ((mult_cont u).comp read_cont)).mul
    (continuous_const (y:=F (Sampling.loc a θ u)))
  simpa only [singleTerm,Function.comp_def,Complex.ofReal_natCast] using! h

theorem term_major (a θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ) (u : Sites r) (X : Path3) :
    ‖singleTerm a θ F u X‖ ≤ (2:ℝ)^r * ‖F (Sampling.loc a θ u)‖ := by
  rw [singleTerm,norm_mul,Complex.norm_natCast]
  have h : ∀ j, readPath X j ≤ 2 := fun j => Nat.le_of_lt_succ (X j).isLt
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast mult_cap h u) (norm_nonneg _)

theorem path_sum (ha : 0 < a) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ) (X : Path3) :
    HasSum (fun u => singleTerm a θ F u X) (pathTest ha θ F X) := by
  have hh : ∀ j, readPath X j ≤ 2 := fun j => Nat.le_of_lt_succ (X j).isLt
  have h := factorial_grouped ha θ (readPath X) F (bounded_series ha θ F hh)
  simp only [nsmul_eq_mul] at h
  exact h

theorem path_cont (ha : 0 < a) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ) :
    Continuous (pathTest ha θ F) := by
  rw [show pathTest ha θ F = fun X => ∑' u, singleTerm a θ F u X from
    funext fun X => (path_sum ha θ F X).tsum_eq.symm]
  exact continuous_tsum (term_cont a θ F) ((summable_grid ha θ F).norm.mul_left ((2:ℝ)^r))
    (term_major a θ F)

theorem path_integral (ha : 0 < a) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ)
    (μ : ProbabilityMeasure Path3) :
    ∫ X, pathTest ha θ F X ∂(μ : Measure Path3) = seriesTest a θ F (fun u => coefficient u μ) := by
  have hi (u : Sites r) : Integrable (singleTerm a θ F u) (μ : Measure Path3) :=
    (term_cont a θ F u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Summable (fun u => ∫ X, ‖singleTerm a θ F u X‖ ∂(μ : Measure Path3)) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      ((summable_grid ha θ F).norm.mul_left ((2:ℝ)^r))
    intro u
    simpa using integral_mono (hi u).norm (integrable_const _) (term_major a θ F u)
  rw [show pathTest ha θ F = fun X => ∑' u, singleTerm a θ F u X from
    funext fun X => (path_sum ha θ F X).tsum_eq.symm,
    ← (hasSum_integral_of_summable_integral_norm hi hs).tsum_eq,seriesTest]
  refine tsum_congr fun u => ?_
  simp only [singleTerm,integral_mul_const,coefficient,← integral_complex_ofReal,
    Complex.ofReal_natCast]

end Mimics.Quad

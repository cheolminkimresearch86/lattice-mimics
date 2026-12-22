module

public import Mimics.LiftMatch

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

variable {b : ℝ} {P : Measure Counts} {μ : ProbabilityMeasure Path3}

theorem series_limit (ha : 0 < a) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ)
    {D : ℕ → Sites r → ℝ} {d : Sites r → ℝ} (hD : ∀ n u, ‖D n u‖ ≤ (2:ℝ)^r)
    (ht : ∀ u, Tendsto (fun n => D n u) atTop (𝓝 (d u))) :
    Tendsto (fun n => seriesTest a θ F (D n)) atTop (𝓝 (seriesTest a θ F d)) := by
  refine tendsto_tsum_of_dominated_convergence ((summable_grid ha θ F).norm.mul_left ((2:ℝ)^r))
    (fun u => ((Complex.continuous_ofReal.tendsto _).comp (ht u)).mul_const _) ?_
  exact Eventually.of_forall fun n u => by
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hD n u) (norm_nonneg _)

theorem transfer_all (ha : 0 < a) (ha' : a < 1) (hB : 0 < B) (hb : b < B)
    (hp : Sampled a P) (h : Approaches a B c μ)
    (θ : ℝ) {F : SchwartzMap (Coordinates r) ℂ} (hf : Box b F) :
    seriesTest a θ F (fun u => coefficient u μ) =
      seriesTest a θ F (fun u => P.real (active u)) := by
  obtain ⟨l,W,hw,ht,hμ⟩ := h
  have hm := grows_size ⟨ha,ha'⟩ ht
  have hs := (ratio ha).comp ht
  have hh := series_limit ha θ F (D:=fun n => gridCoeff (hw n).grid (W n))
    (fun n => coeff_cap _ (hw n).nn (hw n).mass (hw n).cap)
    (fun u => coeff_tendsto (h:=hw) hm hμ u)
  have hr := series_limit ha θ F
    (D:=fun n => gridCoeff (hw n).grid (original (size a (l n)) (l n)))
    (fun n => original_cap (hw n).grid (hw n).cols)
    (original_limit ha hp (fun n => (hw n).grid) (fun n => (hw n).cols)
      (fun n => (hw n).count) hm hs)
  have he : a*b < B*a := by nlinarith
  refine tendsto_nhds_unique (hh.congr' ?_) hr
  filter_upwards [(hs.const_mul B).eventually (le_mem_nhds he)] with n hn
  have hg : 0 < (size a (l n):ℝ) := Nat.cast_pos.mpr (hw n).grid
  change a*b ≤ B * (l n/(size a (l n):ℝ)) at hn
  rw [←mul_div_assoc,le_div_iff₀ hg] at hn
  exact lift_match ha θ hf hB (hw n) (by linarith)

theorem reference_series (ha : 0 < a) (hp : Sampled a P) (θ : ℝ)
    (F : SchwartzMap (Coordinates r) ℂ) :
    seriesTest a θ F (fun u => P.real (active u)) = ∫ C, C.factorialSum F ∂fixed ha θ P := by
  rw [← (grid_expectation hp ha θ F).tsum_eq,seriesTest]
  apply tsum_congr
  intro u
  rw [active_physical hp θ,Complex.real_smul,Complex.ofReal_mul]
  ring

end Mimics.Quad

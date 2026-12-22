module

public import Mimics.PathRestrict
public import Mimics.NoVacuum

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
variable {μ ν κ : ProbabilityMeasure Path3} {S T : Set (ProbabilityMeasure Path3)}
variable {E : Set Path3} {ha : 0 < a}

def pathGrid (ha : 0 < a) (θ : ℝ) := grid ha θ ∘ readPath

theorem path_map (μ : ProbabilityMeasure Path3) (ha : 0 < a) (θ : ℝ) :
    (μ : Measure Path3).map (pathGrid ha θ) = fixed ha θ (asCounts μ) := by
  rw [fixed,asCounts,Measure.map_map (embedding_grid ha θ).measurable read_cont.measurable]
  rfl

theorem slide_path (ha : 0 < a) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ)
    (i : ℤ) (X : Path3) :
    Alignment.centered F (Alignment.loc a 0 i) (pathGrid ha θ X) =
      pathTest ha θ F (roll i X) - Alignment.refMean F := by
  have hs : readPath (roll i X) = shift i (readPath X) := rfl
  rw [pathTest,hs,grid_shift,translate_factorial,Alignment.centered,Alignment.stat,
    Alignment.loc,sub_zero,show -(i:ℝ)*a = -a*i by ring]
  rfl

theorem constant_defect (ha : 0 < a) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ)
    (hi : ∀ k, μ.map (roll k) = μ) (he : InvariantSet μ E) (i : ℤ) :
    (∫ X, Alignment.mask E X * Alignment.centered F (Alignment.loc a 0 i)
      (pathGrid ha θ X) ∂(μ : Measure Path3)) =
    ∫ X in E, pathTest ha θ F X - Alignment.refMean F ∂(μ : Measure Path3) := by
  let D (X : Path3) := pathTest ha θ F X - Alignment.refMean F
  have hm : Measurable D := ((path_cont ha θ F).sub continuous_const).measurable
  have eq : ∫ X in E, D (roll i X) ∂(μ : Measure Path3) =
      ∫ X in E, D X ∂(μ : Measure Path3) := by
    rw [←integral_map (roll_cont i).measurable.aemeasurable hm.aestronglyMeasurable,
      restrict_roll hi he]
  refine Eq.trans ?_ eq
  rw [← integral_indicator he.1]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [Alignment.mask,slide_path,D]
  by_cases hx : X ∈ E <;> simp [hx]

theorem zero_defect (ha : 0 < a) (hB : 0 < B) (hp : μ ∈ pool ha B) (he : InvariantSet μ E)
    (θ : ℝ) (hr : 0 < r) {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) :
    (∫ X in E, pathTest ha θ F X - Alignment.refMean F ∂(μ : Measure Path3)) = 0 := by
  obtain ⟨_,g,_⟩ := envelope_exists hB 1
  have h : Mimic B ((μ : Measure Path3).map (pathGrid ha θ)) := by
    rw [path_map]; exact path_mimic ha hp.2 θ
  have hm : Measurable (pathGrid ha θ) := (embedding_grid ha θ).measurable.comp read_cont.measurable
  have hh := (Alignment.any_multiplier hm ha hB hr (h.2 r hr) (h.2 (r+r) (by omega)) g hf 0
    (Alignment.mask_L2 (P:=(μ : Measure Path3)) he.1).1).1
  simp_rw [constant_defect ha θ F hp.1 he] at hh
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((summable_const_iff _).mp hh))

theorem section_pool (ha : 0 < a) (hB : 0 < B) (hp : μ ∈ pool ha B)
    (he : InvariantSet μ E) (h : (μ : Measure Path3) E ≠ 0) : sectionLaw h ∈ pool ha B := by
  refine ⟨section_roll hp.1 he h,fun θ r hr F hf => ?_⟩
  have hz := zero_defect ha hB hp he θ hr hf
  have hint : Integrable (pathTest ha θ F) ((μ : Measure Path3).restrict E) :=
    (path_cont ha θ F).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hint (integrable_const _),setIntegral_const,
    ←section_int h, ←smul_sub] at hz
  have hn : (μ : Measure Path3).real E ≠ 0 := (ENNReal.toReal_pos h (measure_ne_top _ _)).ne'
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hn)

end Mimics.Quad

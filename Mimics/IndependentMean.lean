module

public import Mimics.AlignedSquares
public import Mimics.OffsetInjective

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open scoped ENNReal
variable {a B : ℝ} {r : ℕ} {ha : 0 < a}
  {ν : Measure ℝ} [IsProbabilityMeasure ν] {Q : Measure Counts} [IsProbabilityMeasure Q]

theorem shifted_sample (ha : 0 < a) (y : ℝ) (N : Counts) :
    seen ha (y,N) = move (a*y) (grid ha 0 N) := by
  change grid ha y N = (grid ha 0 N).translate _
  rw [translate_grid,mul_div_cancel_left₀ _ ha.ne',zero_add]

theorem defect_prod (ha : 0 < a) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Q : Measure Counts) [IsProbabilityMeasure Q] (F : SchwartzMap (Coordinates r) ℂ) (t : ℝ) :
    defect ha (ν.prod Q) F t = (∫ N, stat F t (grid ha 0 N) ∂Q) - refMean F := by
  unfold defect base
  rw [integral_fun_snd (fun N => stat F t (grid ha 0 N)),probReal_univ,one_smul]

theorem averaged_error (d : Frame B r (ν.prod Q) (seen ha))
    {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) (x : ℝ) :
    Integrable (fun y => defect ha (ν.prod Q) F (a*(x+y))) ν ∧
    (∫ y, defect ha (ν.prod Q) F (a*(x+y)) ∂ν) = 0 := by
  let w (p : Joint) := stat F (a*x) (seen ha p)
  have hw : Integrable w (ν.prod Q) := d.stat_int F _
  have he (y : ℝ) : defect ha (ν.prod Q) F (a*(x+y)) =
      (∫ N, w (y,N) ∂Q) - refMean F := by
    rw [defect_prod]
    simp only [w,shifted_sample,stat_move,mul_add]
  simp_rw [he]
  refine ⟨hw.integral_prod_left.sub (integrable_const _),?_⟩
  rw [integral_sub hw.integral_prod_left (integrable_const _),← integral_prod _ hw,
    integral_const,probReal_univ,one_smul]
  exact sub_eq_zero.mpr (d.mean hf _)

omit [IsProbabilityMeasure ν] in
theorem unit_prod (hν : OnUnit ν) (Q : Measure Counts) [IsProbabilityMeasure Q] :
    unitPh (ν.prod Q) := Measure.quasiMeasurePreserving_fst.ae hν

end Mimics.Alignment

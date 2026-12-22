module

public import Mimics.PhaseMesh

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
open scoped ENNReal
variable {a B : ℝ} {r : ℕ} {J : Measure Joint} [IsProbabilityMeasure J]
  {ha : 0 < a}

def seen (ha : 0 < a) (p : Joint) := grid ha p.1 p.2
def base (ha : 0 < a) (p : Joint) := grid ha 0 p.2
def unitPh (J : Measure Joint) : Prop := ∀ᵐ p ∂J, p.1 ∈ Set.Ico (0:ℝ) 1

theorem base_meas (ha : 0 < a) : Measurable (base ha) :=
  (grid_measurable ha).comp (measurable_const.prodMk measurable_snd)

theorem recenter (ha : 0 < a) (p : Joint) :
    base ha p = move (-(a*p.1)) (seen ha p) := by
  change grid ha 0 p.2 = (grid ha p.1 p.2).translate _
  rw [translate_grid,neg_div,mul_div_cancel_left₀ _ ha.ne',add_neg_cancel]

theorem recenter_eval (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ) (t : ℝ)
    (p : Joint) : stat F t (base ha p) = stat F (t+ -(a*p.1)) (seen ha p) := by
  rw [recenter,stat_move]

theorem base_ready (d : Frame B r J (seen ha)) : ∀ᵐ p ∂J, Ready (base ha p) := by
  filter_upwards [d.ready] with p hp
  rw [recenter]
  exact ready_move hp _

theorem base_int (d : Frame B r J (seen ha)) (hj : unitPh J)
    (F : SchwartzMap (Coordinates r) ℂ) (t : ℝ) : Integrable (fun p => stat F t (base ha p)) J := by
  apply ((d.load t).const_mul (cost F + speed F a * a)).mono'
    (factorial_measurable_ae (base_meas ha) (base_ready d) (translated F (fun _ => t)))
  filter_upwards [d.ready,d.finite t,hj] with p hp ht hz
  change ‖stat F t (base ha p)‖ ≤ _
  rw [recenter_eval]
  exact stat_moved_bound hp F _ ht (phase_bound ha hz)

def defect (ha : 0 < a) (J : Measure Joint) (F : SchwartzMap (Coordinates r) ℂ) (t : ℝ) :=
  (∫ p, stat F t (base ha p) ∂J) - refMean F

theorem path_limit (d : Frame B r J (seen ha)) (hj : unitPh J)
    {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) (t : ℝ) :
    Tendsto (fun n => ∫ p, path a (seen ha) Prod.fst F t n p ∂J) atTop
      (𝓝 (defect ha J F t)) := by
  rw [defect,← d.mean hf t,← integral_sub (base_int d hj F t) (d.stat_int F t)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (integrable_finsetSum (range n)
      (fun k _ => d.jump_int a measurable_fst F t n k)).aestronglyMeasurable)
    ((d.load t).const_mul (speed F a * a)) ?_ ?_
  · intro n
    filter_upwards [d.ready,d.finite t,hj] with p hp ht hz
    rw [path_eq a hp hz]
    have hn := node_bound ha (bin_le hz n)
    have hu := stat_lipschitz hp F t ht hn (show |(0:ℝ)| ≤ a by simpa using ha.le)
    rw [add_zero,sub_zero] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (speed_nn _ _))
      (load_nonneg _ _ _))
  · filter_upwards [d.ready,d.finite t,hj] with p hp ht hz
    simp_rw [path_eq a hp hz,recenter_eval]
    refine Tendsto.sub ?_ tendsto_const_nhds
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hl := ((node_limit ha hz).sub (tendsto_const_nhds (x := -(a*p.1)))).abs
    rw [sub_self,abs_zero] at hl
    have hu := (hl.const_mul (speed F a)).mul_const (loadAt r t (seen ha p))
    rw [mul_zero,zero_mul] at hu
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
      rw [dist_eq_norm]
      exact stat_lipschitz hp F t ht (node_bound ha (bin_le hz n)) (phase_bound ha hz)) hu

end Mimics.Alignment

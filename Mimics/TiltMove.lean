module

public import Mimics.TiltSlice

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open Alignment
variable {a : ℝ} {J : Measure Joint} {P : Measure Counts} {c : Coeff} {D : Set Counts}

theorem phase_read (ha : 0 < a) (v : ℝ) (hz : (0:Counts) ∉ D)
    {θ : ℝ} (ht : θ ∈ Set.Ico (0:ℝ) 1) (N : Counts) :
    grid ha θ N ∈ probe a v D ↔ (θ,N) ∈ Set.Ico 0 v ×ˢ D := by
  change (grid ha θ N).count (phaseSet a v) ≠ 0 ∧ readCounts a (grid ha θ N) ∈ D ↔
    θ ∈ Set.Ico 0 v ∧ N ∈ D
  rw [read_grid ha ht]
  by_cases h : N ∈ D
  · have hn : ∃ j, N j ≠ 0 := by
      by_contra! h0
      exact hz ((show N = 0 from funext h0) ▸ h)
    rw [hits ha _ _ hn,Int.fract_eq_self.mpr ht,Set.mem_Ico,and_iff_right ht.1]
  · simp [h]

def back (D : Set Counts) := shift (-1) ⁻¹' D

theorem back_meas (hd : MeasurableSet D) : MeasurableSet (back D) :=
  (translateIndices (-1)).measurable hd

theorem physical_slab (ha : 0 < a) (hj : JointLaw J) (hd : MeasurableSet D)
    (hz : (0:Counts) ∉ D) (he : (physical ha J).map (move a) = physical ha J) (v : ℝ) :
    J (Set.Ico 0 v ×ˢ D) = J (Set.Ico 0 v ×ˢ back D) := by
  have hg := grid_measurable ha
  have hm := probe_meas a v hd
  have hh := congrArg (fun X : Measure Config => X (probe a v D)) he
  simp only [physical,Measure.map_map (move _).measurable hg,
    Measure.map_apply ((move _).measurable.comp hg) hm,Measure.map_apply hg hm] at hh
  refine Eq.trans ?_ (hh.symm.trans ?_)
  · apply measure_congr
    filter_upwards [hj.2] with p hp
    exact (phase_read ha v hz hp p.2).symm
  · apply measure_congr
    filter_upwards [hj.2] with p hp
    change move a (grid ha p.1 p.2) ∈ probe a v D ↔ _
    have ht : move a (grid ha p.1 p.2) = grid ha p.1 (shift (-1) p.2) := by
      rw [grid_shift]
      simp
    rw [ht]
    exact phase_read ha v hz hp _

theorem initial_slice (P : Measure Counts) {D : Set Counts} {s : ℝ}
    (hd : MeasurableSet D) (hs : ∀ N ∈ D, base c N = s) :
    slice c P D 0 = P.real D * (1 + epsilon c * (pulse 0 * s)) := by
  have he : (fun N => density c (0,N)) =ᵐ[P.restrict D]
      fun _ => 1 + epsilon c * (pulse 0 * s) := by
    filter_upwards [ae_restrict_mem hd] with N hN
    rw [density,jointScore,score_at,hs N hN]
  rw [slice,integral_congr_ae he,setIntegral_const,smul_eq_mul]

theorem unequal_slices (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P)
    (hc : balanced P c) (hne : ∃ S, c S ≠ 0) :
    ∃ D : Set Counts, MeasurableSet D ∧ (0:Counts) ∉ D ∧ slice c P D 0 ≠ slice c P (back D) 0 := by
  obtain ⟨D,s,t,hd,hpos,hst,he⟩ := separating_event ha hp hc hne
  have hz : (0:Counts) ∉ D := by
    intro h
    exact hst ((he 0 h).1.symm.trans (he 0 h).2)
  have ht (N) (hn : N ∈ back D) : base c N = t := by
    have hh := (he _ hn).2
    rw [show shift 1 (shift (-1) N) = N by funext i; simp [shift]] at hh
    exact hh
  have hm : P.real (back D) = P.real D := by
    rw [back,←map_measureReal_apply (show Measurable (shift (-1)) from (translateIndices _).measurable) hd,
      Binary.reference_stationary hp]
  refine ⟨D,hd,hz,?_⟩
  rw [initial_slice P hd (fun N hn => (he N hn).1),initial_slice P (back_meas hd) ht,hm]
  intro heq
  exact hst (mul_left_cancel₀ pulse_origin.ne' (mul_left_cancel₀ (epsilon_pos c).ne'
    (add_left_cancel (mul_left_cancel₀ hpos.ne' heq))))

theorem not_step_invariant (ha : 0 < a) (hu : a < 1) (hp : Sampled a P)
    (hc : balanced P c) (hne : ∃ S, c S ≠ 0) :
    (physical ha (tilt c P)).map (move a) ≠ physical ha (tilt c P) := by
  let _ := hp.1
  obtain ⟨D,hd,hz,h⟩ := unequal_slices ⟨ha,hu⟩ hp hc hne
  intro he
  exact h (slice_identified hd (back_meas hd) (fun v _ =>
    physical_slab ha (tilt_joint hp hc) hd hz he v))

end Mimics.Coupling

module

public import Mimics.MixingBlocks
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
/-! Extend mixing twice by the pi-lambda theorem. Domination by the *same*
measure controls the tail of every disjoint union, uniformly in the shift. -/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace Mimics.Binary

theorem real_union (P : Measure Ω) [IsFiniteMeasure P] {f : ℕ → Set Ω}
    (hd : Pairwise (Function.onFun Disjoint f)) (hm : ∀ i, MeasurableSet (f i)) :
    P.real (⋃ i, f i) = ∑' i, P.real (f i) := by
  rw [Measure.real, measure_iUnion hd hm, ENNReal.tsum_toReal_eq (fun i => measure_ne_top _ _)]
  rfl

theorem dominated_extension {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : ℕ → Measure Ω) (hd : ∀ n, ν n ≤ P) (c : ℝ)
    (hb : ∀ I, Tendsto (fun n => (ν n).real (hit I)) atTop (𝓝 (c * P.real (hit I))))
    (E : Set Ω) (he : MeasurableSet E) :
    Tendsto (fun n => (ν n).real E) atTop (𝓝 (c * P.real E)) := by
  have hf (n : ℕ) : IsFiniteMeasure (ν n) :=
    ⟨lt_of_le_of_lt (hd n univ) (measure_lt_top _ _)⟩
  have hu : Tendsto (fun n => (ν n).real univ) atTop (𝓝 (c * P.real univ)) := by
    simpa [hit] using hb ∅
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => Tendsto (fun n => (ν n).real s) atTop (𝓝 (c * P.real s)))
    hit_generate hit_pi ?_ ?_ ?_ ?_ E he
  · simp
  · rintro _ ⟨I,rfl⟩
    exact hb I
  · intro t ht ih
    simp only [measureReal_compl ht, mul_sub]
    exact hu.sub ih
  · intro f disj hm ih
    have hs : Summable (fun i => P.real (f i)) :=
      ENNReal.summable_toReal (by rw [← measure_iUnion disj hm]; exact measure_ne_top _ _)
    simp only [real_union _ disj hm, ← tsum_mul_left]
    refine tendsto_tsum_of_dominated_convergence hs ih ?_
    apply Eventually.of_forall
    intro n i
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hd n _)

variable {P : Measure Ω} {a : ℝ}

theorem mixing_hit_left (ha : 0 < a) (h : DPP a P) (I : Finset ℤ) (F : Set Ω)
    (hf : MeasurableSet F) : mixing P (hit I) F := by
  let _ := h.1
  let ν : ℕ → Measure Ω := fun n => (P.restrict (hit I)).map (move n)
  have hd (n : ℕ) : ν n ≤ P :=
    (Measure.map_mono Measure.restrict_le_self (move_meas n)).trans_eq (stationary h n)
  have he (s : Set Ω) (hs : MeasurableSet s) (n : ℕ) :
      (ν n).real s = P.real (hit I ∩ move n ⁻¹' s) := by
    unfold ν
    rw [map_measureReal_apply (move_meas n) hs,
      measureReal_restrict_apply (move_meas n hs), inter_comm]
  have hl := dominated_extension ν hd (P.real (hit I)) (fun J => by
    simp_rw [he (hit J) (hit_clopen J).1.measurableSet]
    exact mixing_hit ha h I J) F hf
  simp_rw [he F hf] at hl
  exact hl

theorem mixing_all (ha : 0 < a) (h : DPP a P) (E F : Set Ω)
    (he : MeasurableSet E) (hf : MeasurableSet F) : mixing P E F := by
  let _ := h.1
  let ν : ℕ → Measure Ω := fun n => P.restrict (move n ⁻¹' F)
  have ht (s : Set Ω) (hs : MeasurableSet s) (n : ℕ) :
      (ν n).real s = P.real (s ∩ move n ⁻¹' F) := measureReal_restrict_apply hs
  have hl := dominated_extension ν (fun _ => Measure.restrict_le_self) (P.real F) (fun I => by
    simp_rw [ht (hit I) (hit_clopen I).1.measurableSet]
    rw [mul_comm]
    exact mixing_hit_left ha h I F hf) E he
  simp_rw [ht E he] at hl
  rw [mul_comm] at hl
  exact hl

end Mimics.Binary

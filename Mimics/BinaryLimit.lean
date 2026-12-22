module

public import Mimics.CycleLimit
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
/-! Actual probability measures on the compact binary product. We take a
single subsequence of measures, independently of the inclusion event. -/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace Mimics.Binary

abbrev Ω := ℤ → Bool

def hit (I : Finset ℤ) : Set Ω := {x | ∀ j ∈ I, x j = true}

theorem hit_clopen (I : Finset ℤ) : IsClopen (hit I) := by
  have he : hit I = ⋂ i : I, (fun x : Ω => x i.val) ⁻¹' {true} := by
    ext x
    simp [hit]
  rw [he]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply _)

open Mimics.Cycle
variable {M L : ℕ}

def lift (hm : 0 < M) (S : Finset (Fin M)) : Ω := fun i => decide (residue hm i ∈ S)

theorem lift_hit (hm : 0 < M) (S : Finset (Fin M)) (I : Finset ℤ) :
    lift hm S ∈ hit I ↔ I.image (residue hm) ⊆ S := by
  simp [hit, lift, Finset.image_subset_iff]

def mass (hm : 0 < M) (L : ℕ) : Measure Ω :=
  ∑ S : Finset (Fin M), ENNReal.ofReal (prob M L S) • Measure.dirac (lift hm S)

open scoped Classical in
theorem mass_event (hm : 0 < M) (L : ℕ) (E : Set Ω) :
    mass hm L E = ENNReal.ofReal (∑ S : Finset (Fin M) with lift hm S ∈ E, prob M L S) := by
  classical
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => FiniteLaw.weight_nonneg _ i),
    Finset.sum_filter, mass, sum_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases he : lift hm S ∈ E <;> simp [Measure.dirac_apply, he]

theorem mass_univ (hm : 0 < M) (h : L ≤ M) : IsProbabilityMeasure (mass hm L) :=
  ⟨by rw [mass_event]; simp [prob_sum h hm]⟩

theorem mass_inclusion (hm : 0 < M) (L : ℕ) (I : Finset ℤ) :
    (mass hm L).real (hit I) = inc hm L I := by
  rw [Measure.real, mass_event, ENNReal.toReal_ofReal
    (Finset.sum_nonneg (fun i _ => FiniteLaw.weight_nonneg _ i))]
  simp only [lift_hit, inc]

def DPP (a : ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ ∀ I : Finset ℤ,
    P.real (hit I) = Matrix.det (fun i j : I => Kernel a i.val j.val)

theorem exists_binary {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : ∃ P, DPP a P := by
  let μ : ℕ → ProbabilityMeasure Ω := fun n =>
    ⟨mass (period_pos n) (modes a n), mass_univ _ (modes_lt ha n).le⟩
  obtain ⟨P, _, φ, hφ, ht⟩ :=
    isCompact_univ.tendsto_subseq (x := μ) (fun n => mem_univ _)
  refine ⟨(P : Measure Ω), inferInstance, ?_⟩
  intro I
  have h1 := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto ht (hit_clopen I)
  have h2 := (inc_limit ha.1 period_pos (fun n => (modes_lt ha n).le) period_top
    (modes_ratio ha.1.le) I).comp hφ.tendsto_atTop
  have h3 : Tendsto (fun n => (mass (period_pos (φ n)) (modes a (φ n))).real (hit I))
      atTop (𝓝 ((P : Measure Ω).real (hit I))) := by
    rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]
    exact (NNReal.continuous_coe.tendsto _).comp h1
  simp only [mass_inclusion] at h3
  exact tendsto_nhds_unique h3 h2

end Mimics.Binary

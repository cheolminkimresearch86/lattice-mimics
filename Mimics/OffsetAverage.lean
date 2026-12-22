module

public import Mimics.AlignedSquares

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {f g : ℝ → ℝ}

/-- The inverse step uses translations on the real line in lattice units. -/
def moment (ν : Measure ℝ) (s : ℝ) (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y, y^k * f (x + s*y) ∂ν

structure Regular (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  sq : Integrable (fun x => f x ^ 2)
  bound : ∃ C, ∀ x, ‖f x‖ ≤ C

def OnUnit (ν : Measure ℝ) := ∀ᵐ y ∂ν, y ∈ Set.Ico (0:ℝ) 1

theorem unit_int (hν : OnUnit ν) (hf : Continuous f) : Integrable f ν := by
  have hm : ∀ᵐ y ∂ν, y ∈ Set.Icc (0:ℝ) 1 := hν.mono (fun _ h => ⟨h.1,h.2.le⟩)
  have hi : IntegrableOn f (Set.Icc (0:ℝ) 1) ν :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hm] at hi

theorem unit_prod_int (hν : OnUnit ν) {F : ℝ × ℝ → ℝ} (hf : Continuous F) :
    Integrable F (ν.prod ν) := by
  let C := Set.Icc (0:ℝ) 1
  have hh : ∀ᵐ y ∂ν, y ∈ C := hν.mono (fun _ h => ⟨h.1,h.2.le⟩)
  have hm : ∀ᵐ p ∂ν.prod ν, p ∈ C ×ˢ C := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p ∈ C ×ˢ C)
      (measurableSet_Icc.prod measurableSet_Icc)).mpr
    exact hh.mono fun _ hx => hh.mono fun _ hy => ⟨hx,hy⟩
  have hi : IntegrableOn F (C ×ˢ C) (ν.prod ν) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hm] at hi

theorem unit_pow {y : ℝ} (hy : y ∈ Set.Ico (0:ℝ) 1) (k : ℕ) : ‖y^k‖ ≤ 1 := by
  rw [norm_pow,Real.norm_of_nonneg hy.1]
  exact pow_le_one₀ hy.1 hy.2.le

theorem moment_reg (hν : OnUnit ν) (hf : Regular f) (s : ℝ) (k : ℕ) :
    Continuous (moment ν s k f) ∧ ∃ C, ∀ x, ‖moment ν s k f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hf.bound
  have hb (x : ℝ) : ∀ᵐ y ∂ν, ‖y^k * f (x+s*y)‖ ≤ C := by
    filter_upwards [hν] with y hy
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (unit_pow hy k)).trans (hC _)
  refine ⟨continuous_iff_seqContinuous.mpr ?_, C,fun x => ?_⟩
  · intro u x hu
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (unit_int hν (f := fun y => y^k * f (u n + s*y)) (by have := hf.cont;fun_prop)).aestronglyMeasurable)
      (integrable_const _) (fun n => hb _) ?_
    exact ae_of_all _ fun y => (((hf.cont.tendsto _).comp
      (hu.add_const (s*y))).const_mul (y^k))
  · simpa [moment] using norm_integral_le_of_norm_le_const (hb x)

end Mimics.Alignment

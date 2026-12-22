module

public import Mimics.BinaryShift

@[expose] public section
/-! Local convergence is independent of the choice of cycle approximants. -/
noncomputable section
open Filter Topology MeasureTheory Set
namespace Mimics.Binary
open Mimics.Cycle

variable {a : ℝ} {M L : ℕ → ℕ}

def sequenceLaw (hp : ∀ n, 0 < M n) (hl : ∀ n, L n ≤ M n) (n : ℕ) : ProbabilityMeasure Ω :=
  ⟨mass (hp n) (L n), mass_univ _ (hl n)⟩

theorem weak_convergence (ha : 0 < a) (hp : ∀ n, 0 < M n) (hl : ∀ n, L n ≤ M n)
    (hm : Tendsto M atTop atTop) (hr : Tendsto (fun n => L n / (M n : ℝ)) atTop (𝓝 a))
    (P : ProbabilityMeasure Ω) (hP : DPP a (P : Measure Ω)) :
    Tendsto (sequenceLaw hp hl) atTop (𝓝 P) := by
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨Q,_,φ,hφ,hq⟩ := isCompact_univ.tendsto_subseq
    (x := sequenceLaw hp hl ∘ ns) (fun _ => mem_univ _)
  have hD : DPP a (Q : Measure Ω) := by
    refine ⟨inferInstance, fun I => ?_⟩
    have h1 := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hq (hit_clopen I)
    have h2 := (inc_limit ha hp hl hm hr I).comp (hn.comp hφ.tendsto_atTop)
    have h3 : Tendsto (fun n => (mass (hp (ns (φ n))) (L (ns (φ n)))).real (hit I))
        atTop (𝓝 ((Q : Measure Ω).real (hit I))) := by
      rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]
      exact (NNReal.continuous_coe.tendsto _).comp h1
    simp only [mass_inclusion] at h3
    exact tendsto_nhds_unique h3 h2
  have he : Q = P := Subtype.ext (binary_unique hD hP)
  exact ⟨φ, he ▸ hq⟩

theorem clopen_limit (ha : 0 < a) (hp : ∀ n, 0 < M n) (hl : ∀ n, L n ≤ M n)
    (hm : Tendsto M atTop atTop) (hr : Tendsto (fun n => L n / (M n : ℝ)) atTop (𝓝 a))
    {P : Measure Ω} (hP : DPP a P) {E : Set Ω} (he : IsClopen E) :
    Tendsto (fun n => (mass (hp n) (L n)).real E) atTop (𝓝 (P.real E)) := by
  let Q : ProbabilityMeasure Ω := ⟨P, hP.1⟩
  have ht := weak_convergence ha hp hl hm hr Q hP
  exact (NNReal.continuous_coe.tendsto _).comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto ht he)

end Mimics.Binary

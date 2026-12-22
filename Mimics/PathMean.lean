module

public import Mimics.InvariantTest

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

theorem mult_one (u : Sites 1) (N : Counts) :
    multiplicity N u = N (u 0) := by
  let z : Set.range u := ⟨u 0,0,rfl⟩
  let hx : Unique (Set.range u) := ⟨⟨z⟩,by
    rintro ⟨x,i,rfl⟩
    exact Subtype.ext (congrArg u (Subsingleton.elim i 0))⟩
  have hn : Nat.card {i // u i = u 0} = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨⟨0,rfl⟩⟩⟩
  rw [multiplicity,Fintype.prod_unique]
  rw [hx.uniq default |>.trans (hx.uniq z).symm]
  change (N (u 0)).descFactorial (Nat.card {i // u i = u 0}) = _
  rw [hn,Nat.descFactorial_one]

theorem one_coeff (hi : ∀ k, μ.map (roll k) = μ) (u : Sites 1) :
    coefficient u μ = moment0 Nat.cast μ := by
  let f (X : Path3) := (readPath X 0:ℝ)
  have hf : Measurable f := (measurable_of_countable (f:=Nat.cast (R:=ℝ))).comp ((measurable_pi_apply 0).comp read_cont.measurable)
  have he := integral_map (μ:=(μ : Measure Path3)) (roll_cont (u 0)).measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [←ProbabilityMeasure.toMeasure_map,hi] at he
  simp only [coefficient,mult_one,show ∀ X, (readPath X (u 0):ℝ) = f (roll (u 0) X) by
    intro X; simp [f,readPath,roll]]
  exact he.symm

theorem mean_unique (hB : 0 < B) (hm : μ ∈ pool ha B) (hn : ν ∈ pool ha B) :
    moment0 Nat.cast μ = moment0 Nat.cast ν := by
  obtain ⟨_,g,_⟩ := envelope_exists hB 1
  let F := g.test 0 0
  let U : ℂ := ∑' u : Sites 1, F (Sampling.loc a 0 u)
  have he {κ : ProbabilityMeasure Path3} (hk : κ ∈ pool ha B) :
      (moment0 Nat.cast κ : ℂ) * U = Alignment.refMean F := by
    have hh := hk.2 0 1 le_rfl F (g.test_box 0 0)
    rw [path_integral,seriesTest] at hh
    simp_rw [one_coeff hk.1] at hh
    rw [tsum_mul_left] at hh
    exact hh
  have hU : U ≠ 0 := by
    intro hz
    apply Alignment.positive_mean g
    exact (he hm).symm.trans (by rw [hz,mul_zero])
  exact Complex.ofReal_injective (mul_right_cancel₀ hU ((he hm).trans (he hn).symm))

theorem path_ergodic (hB : 0 < B) (hp : ExtremeLaw (pool ha B) μ)
    (he : InvariantSet μ E) : (μ : Measure Path3) E = 0 ∨ (μ : Measure Path3) E = 1 := by
  by_cases h : (μ : Measure Path3) E = 0
  · exact Or.inl h
  right
  by_cases hc : (μ : Measure Path3) Eᶜ = 0
  · rw [←measure_univ (μ:=(μ : Measure Path3)),←measure_add_measure_compl he.1,hc,add_zero]
  have hh := hp.2 _ (section_pool ha hB hp.1 he h) _
    (section_pool ha hB hp.1 (invariant_compl he) hc) (section_split he.1 h hc)
  exact (congrArg (fun ν : ProbabilityMeasure Path3 => (ν : Measure Path3) E) hh).trans
    (section_full h he.1)

theorem counts_ergodic (hB : 0 < B) (hp : ExtremeLaw (pool ha B) μ) :
    ShiftErgodic (asCounts μ) := by
  refine ⟨counts_invariant hp.1.1,fun D hd hi => ?_⟩
  rw [asCounts,Measure.map_apply read_cont.measurable hd]
  refine path_ergodic hB hp ⟨read_cont.measurable hd,fun k => ?_⟩
  exact ae_of_ae_map read_cont.measurable.aemeasurable (hi k)

end Mimics.Quad

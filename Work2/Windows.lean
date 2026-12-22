module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
-- L2 port. Limit tactic imports without changing proof bodies.
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Measurability
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Even-window averaging and the empty event

Section 2, after equation (11). The hypotheses below expose precisely the
centered product kernel that still has to be derived by the pair-spectrum proof.
They do not assume summability of its diffuse covariance. The negative square
in (11) directly bounds the centered window's second moment.
-/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace Work2.Windows

theorem sum_even_alternating (m : ℕ) :
    ∑ i ∈ Finset.range (2*m), (-1 : ℝ)^i = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m+1) = (2*m+1)+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, pow_succ]
    ring

/-- The alternating boundary atom makes zero contribution on every even window. -/
theorem even_covariance_sum_le (m : ℕ) (d : ℝ) (K C : ℕ → ℕ → ℝ)
    (hC : ∀ i j, C i j = (if i = j then (1/2 : ℝ) else 0)
      - (K i j)^2/4 + d * (-1)^i * (-1)^j) :
    ∑ i ∈ Finset.range (2*m), ∑ j ∈ Finset.range (2*m), C i j ≤ (m : ℝ) := by
  let R := Finset.range (2*m)
  have hrow (i : ℕ) (hi : i ∈ R) :
      ∑ j ∈ R, C i j ≤ 1/2 := by
    calc
      _ ≤ ∑ j ∈ R, ((if i = j then (1/2 : ℝ) else 0) + d * (-1)^i * (-1)^j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [hC i j]
        nlinarith [sq_nonneg (K i j)]
      _ = 1/2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [R, hi, sum_even_alternating, Finset.sum_ite_eq, Finset.mem_range.mp hi]
  calc
    _ ≤ ∑ _i ∈ R, (1/2 : ℝ) := Finset.sum_le_sum hrow
    _ = (m : ℝ) := by simp [R]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The centered density observable is the total centered occupation divided by
the physical length m, on 2m half-lattice sites. -/
noncomputable def centeredWindow (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range (2*m), Y i ω) / m

omit [MeasurableSpace Ω] in
theorem centeredWindow_sq (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    (centeredWindow Y m ω)^2 =
      (∑ i ∈ Finset.range (2*m), ∑ j ∈ Finset.range (2*m), Y i ω * Y j ω) / (m : ℝ)^2 := by
  rw [centeredWindow, div_pow, pow_two, Finset.sum_mul_sum]

theorem centeredWindow_sq_integrable (Y : ℕ → Ω → ℝ)
    (hij : ∀ i j, Integrable (fun ω => Y i ω * Y j ω) μ) (m : ℕ) :
    Integrable (fun ω => (centeredWindow Y m ω)^2) μ := by
  simp only [centeredWindow_sq]
  apply Integrable.div_const
  apply integrable_finsetSum
  intro i _
  exact integrable_finsetSum _ fun j _ => hij i j

theorem even_window_second_moment_le (Y : ℕ → Ω → ℝ) (K : ℕ → ℕ → ℝ) (d : ℝ)
    (hij : ∀ i j, Integrable (fun ω => Y i ω * Y j ω) μ)
    (hcov : ∀ i j, (∫ ω, Y i ω * Y j ω ∂μ) =
      (if i = j then (1/2 : ℝ) else 0) - (K i j)^2/4 + d * (-1)^i * (-1)^j)
    (m : ℕ) :
    (∫ ω, (centeredWindow Y m ω)^2 ∂μ) ≤ 1/(m : ℝ) := by
  let R := Finset.range (2*m)
  have hrow (i : ℕ) :
      Integrable (fun ω => ∑ j ∈ R, Y i ω * Y j ω) μ :=
    integrable_finsetSum _ fun j _ => hij i j
  simp only [centeredWindow_sq, integral_div]
  rw [integral_finsetSum R (fun i _ => hrow i)]
  simp_rw [integral_finsetSum R (fun j _ => hij _ j)]
  refine (div_le_div_of_nonneg_right (even_covariance_sum_le m d K _ hcov) (sq_nonneg _)).trans ?_
  by_cases hm : m = 0
  · simp [hm]
  · have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    apply le_of_eq
    field_simp <;> ring

theorem centeredWindow_mean_square_tendsto (Y : ℕ → Ω → ℝ) (K : ℕ → ℕ → ℝ) (d : ℝ)
    (hij : ∀ i j, Integrable (fun ω => Y i ω * Y j ω) μ)
    (hcov : ∀ i j, (∫ ω, Y i ω * Y j ω ∂μ) =
      (if i = j then (1/2 : ℝ) else 0) - (K i j)^2/4 + d * (-1)^i * (-1)^j) :
    Tendsto (fun m => ∫ ω, (centeredWindow Y m ω)^2 ∂μ) atTop (𝓝 0) :=
  squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (even_window_second_moment_le Y K d hij hcov) tendsto_one_div_atTop_nhds_zero_nat

/-- Any measurable event on which all sampled occupations vanish has zero
probability under equation (11). This includes the all-empty event. -/
theorem zero_occupation_event_null [IsFiniteMeasure μ] (Y : ℕ → Ω → ℝ)
    (K : ℕ → ℕ → ℝ) (d : ℝ)
    (hij : ∀ i j, Integrable (fun ω => Y i ω * Y j ω) μ)
    (hcov : ∀ i j, (∫ ω, Y i ω * Y j ω ∂μ) =
      (if i = j then (1/2 : ℝ) else 0) - (K i j)^2/4 + d * (-1)^i * (-1)^j)
    {E : Set Ω} (hE : MeasurableSet E)
    (hempty : ∀ ω ∈ E, ∀ i, Y i ω = -(1/2)) : μ E = 0 := by
  have hbound (m : ℕ) (hm : m ≠ 0) :
      μ.real E ≤ ∫ ω, (centeredWindow Y m ω)^2 ∂μ := by
    rw [← integral_indicator_one hE]
    refine integral_mono ((integrable_const (1:ℝ)).indicator hE)
      (centeredWindow_sq_integrable Y hij m) ?_
    intro ω
    by_cases hω : ω ∈ E
    · have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      have hwin : centeredWindow Y m ω = -1 := by
        simp [centeredWindow, hempty ω hω, nsmul_eq_mul]
        field_simp
      simp [Set.indicator_of_mem hω, hwin]
    · simp [Set.indicator_of_notMem hω, sq_nonneg]
  apply (measureReal_eq_zero_iff (measure_ne_top μ E)).mp
  apply le_antisymm _ (measureReal_nonneg)
  apply ge_of_tendsto (centeredWindow_mean_square_tendsto Y K d hij hcov)
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact hbound m (by omega)

/-- A measure-preserving map remains measure preserving under conditioning on
an invariant event, including when the equality only holds up to null sets. -/
theorem conditional_preserving {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {E : Set Ω} (hE : MeasurableSet E) (hinv : T ⁻¹' E =ᵐ[μ] E) :
    MeasurePreserving T (ProbabilityTheory.cond μ E) (ProbabilityTheory.cond μ E) := by
  refine ⟨hT.measurable, ?_⟩
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul, ← Measure.restrict_congr_set hinv, ← Measure.restrict_map hT.measurable hE,
    hT.map_eq, Measure.restrict_congr_set hinv]
  exact hT.measurable.aemeasurable

/-- If one step interchanges the two parity events and the empty event is null,
each event has half the probability of their union. -/
theorem parity_event_probabilities [IsFiniteMeasure μ] {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {E₀ E₁ : Set Ω}
    (hE₁ : MeasurableSet E₁) (hswap : T ⁻¹' E₁ = E₀)
    (hempty : μ (E₀ ∩ E₁) = 0) :
    μ.real E₀ = μ.real (E₀ ∪ E₁) / 2 ∧ μ.real E₁ = μ.real (E₀ ∪ E₁) / 2 := by
  have heq : μ E₀ = μ E₁ := by rw [← hswap]; exact hT.measure_preimage hE₁.nullMeasurableSet
  have heqr : μ.real E₀ = μ.real E₁ := congrArg ENNReal.toReal heq
  have hsum := measureReal_union_add_inter (μ := μ) (s := E₀) hE₁
  have hz : μ.real (E₀ ∩ E₁) = 0 := by simp [measureReal_def, hempty]
  constructor <;> linarith

/-- Vacancy of one prescribed congruence class. Manuscript E₀ is vacancy 1. -/
def vacant (r : ℤ) : Set (ℤ → ℕ) := {N | ∀ j, j % 2 = r → N j = 0}

theorem measurableSet_vacant (r : ℤ) : MeasurableSet (vacant r) := by
  show MeasurableSet {N : ℤ → ℕ | ∀ j, j % 2 = r → N j = 0}
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact (measurable_pi_apply j) (measurableSet_singleton 0)

def siteShift (k : ℤ) (N : ℤ → ℕ) (j : ℤ) : ℕ := N (k+j)

theorem vacant_preimage_one :
    (siteShift 1) ⁻¹' vacant 0 = vacant 1 := by
  ext N
  change (∀ j : ℤ, j % 2 = 0 → N (1+j) = 0) ↔ _
  constructor
  · intro h j hj
    have hj' : (j-1) % 2 = 0 := by omega
    simpa using h (j-1) hj'
  · intro h j hj
    exact h (1+j) (by omega)

theorem vacant_preimage_two (r : ℤ) :
    (siteShift 2) ⁻¹' vacant r = vacant r := by
  ext N
  change (∀ j : ℤ, j % 2 = r → N (2+j) = 0) ↔ _
  constructor
  · intro h j hj
    have hj' : (j-2) % 2 = r := by omega
    simpa using h (j-2) hj'
  · intro h j hj
    exact h (2+j) (by omega)

theorem all_empty_iff (N : ℤ → ℕ) :
    N ∈ vacant 1 ∩ vacant 0 ↔ ∀ j, N j = 0 := by
  constructor
  · rintro ⟨h₁,h₀⟩ j
    by_cases hj : j % 2 = 0
    · exact h₀ j hj
    · exact h₁ j (by omega)
  · intro h
    exact ⟨fun j _ => h j, fun j _ => h j⟩

/-- Equality (11) plus integrability alone excludes the all-empty occupation law
component. The kernel and boundary coefficient are left as explicit inputs. -/
theorem empty_null_of_pair_kernel (Q : Measure (ℤ → ℕ)) [IsFiniteMeasure Q]
    (K : ℕ → ℕ → ℝ) (d : ℝ)
    (hij : ∀ i j : ℕ, Integrable (fun N : ℤ → ℕ =>
      ((N i : ℝ) - 1/2) * ((N j : ℝ) - 1/2)) Q)
    (hcov : ∀ i j : ℕ, (∫ N, ((N i : ℝ) - 1/2) * ((N j : ℝ) - 1/2) ∂Q) =
      (if i = j then (1/2 : ℝ) else 0) - (K i j)^2/4 + d * (-1)^i * (-1)^j) :
    Q (vacant 1 ∩ vacant 0) = 0 := by
  apply zero_occupation_event_null (fun i (N : ℤ → ℕ) => (N (i : ℤ) : ℝ) - 1/2)
    K d hij hcov ((measurableSet_vacant 1).inter (measurableSet_vacant 0))
  intro N hN i
  simp [(all_empty_iff N).1 hN (i:ℤ)]

/-- The actual parity events and conditional two-step law for a stationary
integer occupation sequence, with the all-empty nullity supplied by the pair step. -/
theorem parity_conditioning (Q : Measure (ℤ → ℕ)) [IsFiniteMeasure Q]
    (hs : ∀ k : ℤ, MeasurePreserving (siteShift k) Q Q) (h0 : Q (vacant 1 ∩ vacant 0) = 0) :
    (Q.real (vacant 1) = Q.real (vacant 1 ∪ vacant 0) / 2 ∧
     Q.real (vacant 0) = Q.real (vacant 1 ∪ vacant 0) / 2) ∧
    MeasurePreserving (siteShift 2)
      (ProbabilityTheory.cond Q (vacant 1)) (ProbabilityTheory.cond Q (vacant 1)) := by
  refine ⟨parity_event_probabilities (hs 1) (measurableSet_vacant 0) vacant_preimage_one h0, ?_⟩
  exact conditional_preserving (hs 2) (measurableSet_vacant 1)
    (by rw [vacant_preimage_two])

#print axioms sum_even_alternating
#print axioms even_covariance_sum_le
#print axioms centeredWindow_sq
#print axioms centeredWindow_sq_integrable
#print axioms even_window_second_moment_le
#print axioms centeredWindow_mean_square_tendsto
#print axioms zero_occupation_event_null
#print axioms conditional_preserving
#print axioms parity_event_probabilities
#print axioms measurableSet_vacant
#print axioms vacant_preimage_one
#print axioms vacant_preimage_two
#print axioms all_empty_iff
#print axioms empty_null_of_pair_kernel
#print axioms parity_conditioning

end Work2.Windows

module

public import Work2.Sine
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Section 3. From the zero anchored triangle integral to simultaneous confinement.
The upstream Fourier approximation, continuum integral and local moment estimates
are separate obligations. The input law below is the pushforward occupation law. -/

open MeasureTheory

namespace Work2

/-- Relative Fourier slice for a three-point test (Section 3). -/
theorem triple_band_identity (u v : ℝ) :
    |u| + |v| + |u + v| = 2 * max (max |u| |v|) |u + v| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

/-- Number of ordered triples of distinct labels at sites `0,j,k`. -/
def anchoredTripleCount (N : ℤ → ℕ) (j k : ℤ) : ℕ :=
  if j = 0 then
    if k = 0 then falling3 (N 0) else falling2 (N 0) * N k
  else if k = 0 then falling2 (N 0) * N j
  else if j = k then N 0 * falling2 (N j)
  else N 0 * N j * N k

/-- A summand of the anchored triangle expectation, without the common factor `2`. -/
noncomputable def triangleTerm (Q : Measure (ℤ → ℕ)) (u : ℤ × ℤ) : ℝ :=
  triangleKernel halfSine 0 u.1 u.2 * ∫ N, (anchoredTripleCount N u.1 u.2 : ℝ) ∂Q

/-- After the sum has been identified with zero, a single sitewise term of positive
kernel weight has zero multiplicity almost surely. The `Integrable` input rules
out the default zero value of the Bochner integral of a non-integrable function. -/
theorem ae_count_zero_of_triangle (Q : Measure (ℤ → ℕ))
    (hzero : HasSum (triangleTerm Q) 0) (j k : ℤ)
    (hw : 0 < triangleKernel halfSine 0 j k)
    (hi : Integrable (fun N => (anchoredTripleCount N j k : ℝ)) Q) :
    ∀ᵐ N ∂Q, anchoredTripleCount N j k = 0 := by
  have hn (u : ℤ × ℤ) : 0 ≤ triangleTerm Q u :=
    mul_nonneg (halfSine_triangle_nonneg _ _ _) (integral_nonneg (by intro N; positivity))
  have hz : triangleTerm Q (j, k) = 0 :=
    le_antisymm (le_hasSum hzero (j, k) (fun u _ => hn u)) (hn (j, k))
  change triangleKernel halfSine 0 j k * (∫ N, (anchoredTripleCount N j k : ℝ) ∂Q) = 0 at hz
  have hi0 := (mul_eq_zero.mp hz).resolve_left hw.ne'
  have h := (integral_eq_zero_iff_of_nonneg (by intro N; positivity) hi).mp hi0
  filter_upwards [h] with N hN
  change (anchoredTripleCount N j k : ℝ) = 0 at hN
  exact_mod_cast hN

/-- Third moments at the two sites dominate the repeated-site summand in the
last paragraph of Lemma 1. This also works for the ergodic third-order statement. -/
theorem integrable_repeated_triple (Q : Measure (ℤ → ℕ))
    (h3 : ∀ i : ℤ, Integrable (fun N : ℤ → ℕ => (N i : ℝ)^3) Q) (k : ℤ) :
    Integrable (fun N => (anchoredTripleCount N 0 k : ℝ)) Q := by
  have bound (N : ℤ → ℕ) : anchoredTripleCount N 0 k ≤ (N 0)^3 + (N k)^3 := by
    by_cases hk : k = 0
    · subst k
      simp only [anchoredTripleCount, if_pos, falling3]
      calc
        _ ≤ N 0 * N 0 * N 0 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le ..)) (Nat.sub_le ..)
        _ ≤ _ := by simp only [pow_succ, pow_zero, one_mul]; omega
    · simp only [anchoredTripleCount, if_pos, if_neg hk, falling2]
      rcases le_total (N 0) (N k) with h | h
      · calc
          _ ≤ N k * N k * N k := Nat.mul_le_mul_right _ (Nat.mul_le_mul h ((Nat.sub_le ..).trans h))
          _ ≤ _ := by simp only [pow_succ, pow_zero, one_mul]; omega
      · calc
          _ ≤ N 0 * N 0 * N 0 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le ..)) h
          _ ≤ _ := by simp only [pow_succ, pow_zero, one_mul]; omega
  have measurable_term : Measurable (fun N : ℤ → ℕ => (anchoredTripleCount N 0 k : ℝ)) := by
    by_cases hk : k = 0
    · subst k
      simpa [anchoredTripleCount, Function.comp_def] using
        (measurable_of_countable (fun a : ℕ => (falling3 a : ℝ))).comp (measurable_pi_apply (0:ℤ))
    · have hf : Measurable (fun N : ℤ → ℕ => falling2 (N 0)) := (measurable_of_countable (fun a : ℕ => falling2 a)).comp (measurable_pi_apply (0:ℤ))
      exact (measurable_of_countable (fun a : ℕ => (a:ℝ))).comp (by
        convert hf.mul (measurable_pi_apply k) using 1
        funext N
        simp [anchoredTripleCount, hk])
  apply ((h3 0).add (h3 k)).mono' measurable_term.aestronglyMeasurable
  apply ae_of_all
  intro N
  simp only [Real.norm_natCast, Pi.add_apply]
  exact_mod_cast bound N

/-- An almost-sure conclusion under the law of the full sequence. Only the anchored
triangle identity and local integrability remain as analytic inputs; shift invariance
transports the origin result, and the two countable intersections are explicit. -/
theorem ae_confinement_of_triangle (Q : Measure (ℤ → ℕ))
    (hs : ∀ i : ℤ, MeasurePreserving (fun (N : ℤ → ℕ) j => N (i + j)) Q Q)
    (hzero : HasSum (triangleTerm Q) 0)
    (h3 : ∀ i : ℤ, Integrable (fun N : ℤ → ℕ => (N i : ℝ)^3) Q) :
    ∀ᵐ N ∂Q, (∀ i, N i ≤ 2) ∧
      (∀ i j, 2 ≤ N i → (j - i) % 2 = 1 → N j = 0) := by
  have hi := integrable_repeated_triple Q h3
  have h0 : ∀ᵐ N ∂Q, falling3 (N 0) = 0 := by
    simpa [anchoredTripleCount, Function.comp_def] using
      ae_count_zero_of_triangle Q hzero 0 0 (by simp) (hi 0)
  have hk : ∀ᵐ N ∂Q, ∀ k : ℤ, k % 2 = 1 → falling2 (N 0) * N k = 0 := by
    apply ae_all_iff.mpr
    intro k
    by_cases hodd : k % 2 = 1
    · have hne : k ≠ 0 := by omega
      have hw := halfSine_triangle_double_odd_positive 0 k (by simpa using hodd)
      have h := ae_count_zero_of_triangle Q hzero 0 k hw (hi k)
      filter_upwards [h] with N hN
      simpa [anchoredTripleCount, hne, hodd] using hN
    · exact ae_of_all _ (fun _ h => (hodd h).elim)
  have hall : ∀ᵐ N ∂Q, ∀ i : ℤ, falling3 (N i) = 0 ∧
      ∀ k : ℤ, k % 2 = 1 → falling2 (N i) * N (i + k) = 0 := by
    apply ae_all_iff.mpr
    intro i
    have h := (hs i).quasiMeasurePreserving.ae (h0.and hk)
    simpa only [add_zero] using h
  filter_upwards [hall] with N hN
  refine ⟨fun i => falling3_zero_implies_le_two _ (hN i).1, ?_⟩
  intro i j hi' hodd
  have hz := (hN i).2 (j - i) hodd
  rw [show i + (j - i) = j by omega] at hz
  exact (Nat.mul_eq_zero.mp hz).resolve_left (falling2_pos_of_ge_two _ hi').ne'

#print axioms triple_band_identity
#print axioms ae_count_zero_of_triangle
#print axioms integrable_repeated_triple
#print axioms ae_confinement_of_triangle

end Work2

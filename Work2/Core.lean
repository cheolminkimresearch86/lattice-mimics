module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Work 2: first finite/algebraic proof obligations

Source: frozen manuscript v0.9.2, Sections 3 and 5.
The hypotheses of these small lemmas are explicit and
must be derived from the original process/correlation assumptions in later
modules. This is not a formalization of the manuscript's Theorem 1.
-/

namespace Work2

/-- Among three integer sites at least two have the same parity. -/
theorem three_parity (i j k : ℤ) :
    i % 2 = j % 2 ∨ i % 2 = k % 2 ∨ j % 2 = k % 2 := by
  omega

/-- The half-lattice sinc product, with the lattice kernel left as an
    explicit argument until its analytic properties are proved. -/
noncomputable def triangleKernel (s : ℤ → ℝ) (i j k : ℤ) : ℝ :=
  s (j - i) * s (k - i) * s (k - j)

/-- The geometric part of the three-point test: no contribution from
    three distinct half-lattice sites. `evenZero` must later be proved
    for s(m) = sinc(m/2) in the manuscript's normalization. -/
theorem triangle_distinct_zero
    (s : ℤ → ℝ)
    (evenZero : ∀ m : ℤ, m ≠ 0 → m % 2 = 0 → s m = 0)
    (i j k : ℤ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    triangleKernel s i j k = 0 := by
  rcases three_parity i j k with hp | hp | hp
  · have hz := evenZero (j - i) (by omega) (by omega)
    simp [triangleKernel, hz]
  · have hz := evenZero (k - i) (by omega) (by omega)
    simp [triangleKernel, hz]
  · have hz := evenZero (k - j) (by omega) (by omega)
    simp [triangleKernel, hz]

/-- The same product is nonnegative even when occurrences coincide. -/
theorem triangle_nonneg
    (s : ℤ → ℝ) (h0 : s 0 = 1) (hsym : ∀ m : ℤ, s (-m) = s m)
    (evenZero : ∀ m : ℤ, m ≠ 0 → m % 2 = 0 → s m = 0)
    (i j k : ℤ) : 0 ≤ triangleKernel s i j k := by
  by_cases hij : i = j
  · subst j
    simpa only [triangleKernel, sub_self, h0, one_mul] using
      (mul_self_nonneg (s (k - i)))
  by_cases hik : i = k
  · subst k
    have heq : i - j = -(j - i) := by omega
    simpa only [triangleKernel, sub_self, h0, mul_one, heq, hsym] using
      (mul_self_nonneg (s (j - i)))
  by_cases hjk : j = k
  · subst k
    simpa only [triangleKernel, sub_self, h0, mul_one] using
      (mul_self_nonneg (s (j - i)))
  simpa only [triangle_distinct_zero s evenZero i j k hij hik hjk] using
    (le_refl (0 : ℝ))

/-- A double occurrence and an opposite-parity occurrence give a
    strictly positive contribution. The actual sinc nonvanishing
    assertion is a later analytic obligation. -/
theorem triangle_double_odd_positive
    (s : ℤ → ℝ) (h0 : s 0 = 1)
    (oddNonzero : ∀ m : ℤ, m % 2 = 1 → s m ≠ 0)
    (i k : ℤ) (hodd : (k - i) % 2 = 1) :
    0 < triangleKernel s i i k := by
  have hs : s (k - i) ≠ 0 := oddNonzero _ hodd
  have hsq : 0 < (s (k - i)) ^ 2 := sq_pos_of_ne_zero hs
  simp only [triangleKernel, sub_self, h0, one_mul]
  nlinarith [hsq]

/-- Natural-number falling factorials, corresponding to distinct labels
    at a repeated site, not distinct spatial locations. -/
def falling2 (n : ℕ) : ℕ := n * (n - 1)
def falling3 (n : ℕ) : ℕ := n * (n - 1) * (n - 2)

theorem falling3_zero_implies_le_two (n : ℕ) (h : falling3 n = 0) :
    n ≤ 2 := by
  by_contra hn
  have h1 : 0 < n := by omega
  have h2 : 0 < n - 1 := by omega
  have h3 : 0 < n - 2 := by omega
  have hp : 0 < falling3 n := Nat.mul_pos (Nat.mul_pos h1 h2) h3
  omega

theorem falling2_pos_of_ge_two (n : ℕ) (hn : 2 ≤ n) :
    0 < falling2 n := by
  unfold falling2
  exact Nat.mul_pos (by omega) (by omega)

/-- Configurations supported on one of the two integer parities. -/
def SingleParity (N : ℤ → ℕ) : Prop :=
  (∀ k : ℤ, N (2 * k) = 0) ∨ (∀ k : ℤ, N (2 * k + 1) = 0)

def IsSimple (N : ℤ → ℕ) : Prop := ∀ j, N j ≤ 1

/-- Deterministic consequence of the vanishing nonnegative factorial
    products in Lemma 1. Obtaining these hypotheses almost surely from
    the analytic correlation integral is not included here. -/
theorem double_forces_single_parity
    (N : ℤ → ℕ)
    (hprod : ∀ i j : ℤ, (j - i) % 2 = 1 → falling2 (N i) * N j = 0)
    (i : ℤ) (hi : 2 ≤ N i) : SingleParity N := by
  have hf : 0 < falling2 (N i) := falling2_pos_of_ge_two _ hi
  have hvan : ∀ j : ℤ, (j - i) % 2 = 1 → N j = 0 := by
    intro j hj
    have hz := hprod i j hj
    by_contra hn
    have hp : 0 < N j := Nat.pos_of_ne_zero hn
    have hmul : 0 < falling2 (N i) * N j := Nat.mul_pos hf hp
    omega
  by_cases hp : i % 2 = 0
  · right
    intro k
    exact hvan (2 * k + 1) (by omega)
  · left
    intro k
    exact hvan (2 * k) (by omega)

theorem simple_or_single_parity
    (N : ℤ → ℕ)
    (hprod : ∀ i j : ℤ, (j - i) % 2 = 1 → falling2 (N i) * N j = 0) :
    IsSimple N ∨ SingleParity N := by
  classical
  by_cases h : ∃ i : ℤ, 2 ≤ N i
  · obtain ⟨i, hi⟩ := h
    exact Or.inr (double_forces_single_parity N hprod i hi)
  · left
    intro j
    by_contra hj
    exact h ⟨j, by omega⟩

/-- The scalar conclusion of Section 5, after both spectral identities
    have been independently established. -/
theorem spectral_scalar_closure (c p : ℝ) (hp : 0 ≤ p)
    (lower : p / 2 ≤ c) (value : c = p / 4) : p = 0 ∧ c = 0 := by
  constructor <;> linarith

/-- Scalar part of the ergodic argument. It does not assume fourth-order
    matching. The invariant event and the strict pair upper bound must
    be proved separately. -/
theorem ergodic_scalar_closure (c p : ℝ)
    (hp : p = 0 ∨ p = 1) (lower : p / 2 ≤ c) (upper : c < 1 / 2) : p = 0 := by
  rcases hp with h | h
  · exact h
  · exfalso
    linarith

#print axioms Work2.three_parity
#print axioms Work2.triangle_distinct_zero
#print axioms Work2.triangle_nonneg
#print axioms Work2.triangle_double_odd_positive
#print axioms Work2.falling3_zero_implies_le_two
#print axioms Work2.falling2_pos_of_ge_two
#print axioms Work2.double_forces_single_parity
#print axioms Work2.simple_or_single_parity
#print axioms Work2.spectral_scalar_closure
#print axioms Work2.ergodic_scalar_closure

end Work2

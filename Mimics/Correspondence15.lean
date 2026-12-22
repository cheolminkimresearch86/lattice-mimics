module

public import Mimics.CenteredStock
public import Mimics.PaperRounding
public import Mimics.DyadicEndpoint
public import Mimics.CountMarginal
public import Mimics.Applications12
public import Mimics.Corollary83

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Mimics

theorem classification_101 : ClassificationGoal := ⟨reference,theorem_A,theorem_B,theorem_C_dyadic⟩

/-- The count-law separation in Proposition 9.1 holds for the specified
reference, with the same parameters as the uniqueness theorem. -/
theorem Coupling.nonreference (a B : ℝ) (ha : 0 < a) (hb : 0 < B) (hw : a*(1+B) ≤ 1)
    (P : Measure Counts) (hp : Sampled a P) :
    Coupling.calibrated ha B (uniform.prod P) ∧
    ∃ J, Coupling.calibrated ha B J ∧ physical ha J ≠ physical ha (uniform.prod P) ∧
      (physical ha J).map (move a) ≠ physical ha J ∧
      (∀ Q : Measure Counts, IsProbabilityMeasure Q → J ≠ uniform.prod Q) ∧
      J.map Prod.snd ≠ P := by
  obtain ⟨Q,J,hq,h0,hj,h1,h2,h3,h4⟩ := Coupling.proposition_9_1_strong ha hb hw
  have he := (reference a ⟨ha,by nlinarith⟩).unique hq hp
  subst Q
  exact ⟨h0,J,hj,h1,h2,h3,h4⟩

/-- The polynomial convergence claim makes no demand on an initial term
whose available test order is insufficient. -/
theorem Stability.eventual_integrability {P : Measure Counts} {Q : ℕ → Measure Counts}
    (h : Stability.Stable P Q) (J : Finset ℤ) (p : MvPolynomial J ℝ) :
    ∀ᶠ n in atTop, ∀ k : ℤ, Integrable (Stability.value (fun j : J => k+j.val) p) (Q n) :=
  (h.2.1 J p 1 zero_lt_one).mono fun _ hn k => (hn k).1

end Mimics

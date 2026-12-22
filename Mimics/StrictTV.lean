module

public import Mimics.StrictUnique

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {N k n r : ℕ} {I S W : Finset ℤ}

open Parity Scalar
variable {M R m : ℕ} {X : Counts} {u b : ℝ}
open Real Mimics.Cycle
open Quad (block block_turn block_add forward sn)
variable {E : ℝ} {T : Finset (Fin M)} {z : ℕ → ℕ}
variable {t : ℕ} {x y : ℝ} {i j : ℤ}

/-- Uniform event version of the retained total variation limit, prior to passing
to cylinders. Neither the scale nor its success probability depends on the rival. -/
theorem window_tv (hB : 0 < B) (hw : a*(1+B) ≤ 1) (hp : Sampled a P)
    (hμ : Fair μ) (w : Windows a θ B P μ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ Q : Measure Counts, IsProbabilityMeasure Q →
      Mimic B (fixed ha θ Q) → ∀ D : Set (Multiset ℤ),
        |(retained P μ (w.v t)).real D - (retained Q μ (w.v t)).real D| < ε := by
  let _ := hp.1
  have h0 := ((tendsto_pow_atTop (by decide : (17:ℕ) ≠ 0)).comp w.top).const_div_atTop (2700:ℝ)
  have hu := h0.add w.high
  rw [zero_add] at hu
  filter_upwards [w.top.eventually (eventually_ge_atTop 2),w.band,w.mesh,w.tests,
      hu.eventually (gt_mem_nhds he)] with t ht hb hm hs hl Q hq h D
  choose! u hh using hs
  have hc := one_window ht hm.1 hm.2 hB hw hp h hμ (w.prob t) hb hh
  have hd := hc Dᶜ
  have hmD : MeasurableSet D := (Set.to_countable _).measurableSet
  rw [measureReal_compl hmD,measureReal_compl hmD,probReal_univ,probReal_univ] at hd
  change 2700 / (w.scale t)^17 + (retained P μ (w.v t)).real (patterns (w.family t))ᶜ < ε at hl
  rw [abs_lt]
  constructor <;> linarith [hc D]

theorem strict_tv (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (hs : threshold P < a*B) (θ : ℝ) (hμ : Fair μ) :
    ∃ w : Windows a θ B P μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in atTop, ∀ Q : Measure Counts, IsProbabilityMeasure Q →
        Mimic B (fixed ha θ Q) → ∀ D : Set (Multiset ℤ),
          |(retained P μ (w.v t)).real D - (retained Q μ (w.v t)).real D| < ε := by
  obtain ⟨w⟩ := strict_windows ⟨ha,by nlinarith⟩ hB hp hs θ hμ
  exact ⟨w,fun _ he => window_tv hB hw hp hμ w he⟩

end Mimics.Pattern

module

public import Mimics.Spec21
public import Mimics.Absolute

@[expose] public section
/-! Match the detached statement and discharge L1's summability premise. -/
noncomputable section
open MeasureTheory Work2.Model Set
namespace Mimics

theorem section21 : Section21Goal := by
  refine ⟨fun _ => sineDensity_bounds, fun _ => reference_integrable, ?_⟩
  intro B hB
  obtain ⟨_,g,_⟩ := envelope_exists hB 1
  refine ⟨g.mass,g.mass_nn,?_⟩
  intro X h
  let _ := h.1
  constructor
  · filter_upwards [ae_all_orders hB (by decide : 0 < 1) (h.2 1 le_rfl)] with C hC
    exact fun n F => (hC n F).norm
  intro r hr
  have H := h.2 r hr
  refine ⟨local_moments hB hr H, ?_, fun F => (schwartz_of_order hB hr H F).2⟩
  intro s
  have hs : s+1-s ≤ 1 := by linarith
  obtain ⟨hi,hm⟩ := factorial_moment hr H g s (s+1) hs
  refine ⟨?_, ?_, (ordinary_moment hr H g s (s+1) hs).2⟩
  · simp only [realCount_localN, Nat.floor_natCast]
    exact hi
  · simpa only [realCount_localN, Nat.floor_natCast, falling] using hm

/-- This grouping is valid even with repeated sites and dependent phase. -/
theorem grouped_ae {a B : ℝ} (ha : 0 < a) (hB : 0 < B) {J : Measure Joint}
    (h : Mimic B (physical ha J)) :
    ∀ᵐ p ∂J, ∀ (r : ℕ) (F : SchwartzMap (Coordinates r) ℂ),
      HasSum (fun s : Fin r → ℤ => multiplicity p.2 s • F (fun i => site a p.1 (s i)))
        ((grid ha p.1 p.2).factorialSum F) := by
  let _ := h.1
  have ht := ae_all_orders hB (by decide : 0 < 1) (h.2 1 le_rfl)
  filter_upwards [ae_of_ae_map (grid_measurable ha).aemeasurable ht] with p hp
  exact fun r F => factorial_grouped ha p.1 p.2 F (hp r F)

end Mimics

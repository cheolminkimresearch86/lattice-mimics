module

public import Work2.Cells

@[expose] public section

/-! A measurable canonical phase without a measurable choice of occupied label.
Test all rational initial segments of the fixed half-cells and take the infimum. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Work2.Model.Config

theorem count_ne_zero_iff (C : Config) (s : Set ℝ) :
    C.count s ≠ 0 ↔ ∃ x ∈ s, C.mult x ≠ 0 := by
  classical
  constructor
  · intro hc
    by_contra! h
    apply hc
    apply ENNReal.tsum_eq_zero.mpr
    intro x
    by_cases hx : x ∈ s <;> simp [hx, h]
  · rintro ⟨x, hx, hm⟩ hc
    have h := ENNReal.tsum_eq_zero.mp hc x
    exact hm (by simpa [hx] using h)

def phaseHit (C : Config) (q : ℚ) : Prop :=
  0 < (q : ℝ) ∧ (q : ℝ) < 1/2 ∧ ∃ j : ℤ, C.count (Ico ((j:ℝ)/2) ((j:ℝ)/2+q)) ≠ 0

open Classical in
def phaseCut (C : Config) (q : ℚ) : ℝ := if C.phaseHit q then q else 1/2

def rawPhase (C : Config) : ℝ := ⨅ q : ℚ, C.phaseCut q

open Classical in
def phase (C : Config) : ℝ := if C.rawPhase = 1/2 then 0 else C.rawPhase

theorem rawPhase_eq (C : Config) {θ : ℝ} (hθ : θ ∈ Ico 0 (1/2:ℝ))
    (hs : C.OnHalfLattice θ) (hp : ∃ x, C.mult x ≠ 0) : C.rawPhase = θ := by
  classical
  have hit : ∀ q : ℚ, C.phaseHit q ↔ θ < q ∧ (q : ℝ) < 1/2 := by
    intro q
    constructor
    · rintro ⟨_, hq, j, hc⟩
      obtain ⟨x, hmem, hm⟩ := (count_ne_zero_iff C _).1 hc
      obtain ⟨i, rfl⟩ := hs x hm
      obtain ⟨hl, hr⟩ := hmem
      have hmcell : θ + (i:ℝ)/2 ∈ halfCell j := ⟨hl, by linarith⟩
      have eq := (site_mem_halfCell_iff hθ i j).1 hmcell
      subst j
      exact ⟨by linarith, hq⟩
    · rintro ⟨hθq, hq⟩
      obtain ⟨x, hm⟩ := hp
      obtain ⟨i, rfl⟩ := hs x hm
      refine ⟨lt_of_le_of_lt hθ.1 hθq, hq, i, (count_ne_zero_iff C _).2 ?_⟩
      exact ⟨_, ⟨by linarith [hθ.1], by linarith⟩, hm⟩
  have lb : ∀ q, θ ≤ C.phaseCut q := by
    intro q
    unfold phaseCut
    split_ifs with h
    · exact ((hit q).1 h).1.le
    · exact hθ.2.le
  apply le_antisymm _ (le_ciInf lb)
  by_contra! h
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_min h hθ.2)
  have hb : BddBelow (range C.phaseCut) := ⟨θ, by rintro _ ⟨q, rfl⟩; exact lb q⟩
  have hcut := ciInf_le hb q
  have hh := (hit q).2 ⟨hq₁, (lt_min_iff.1 hq₂).2⟩
  change C.rawPhase ≤ C.phaseCut q at hcut
  rw [phaseCut, if_pos hh] at hcut
  exact (not_lt_of_ge hcut) (lt_min_iff.1 hq₂).1

theorem phase_empty (C : Config) (he : ∀ x, C.mult x = 0) : C.phase = 0 := by
  classical
  have hh (q : ℚ) : ¬ C.phaseHit q := by
    rintro ⟨_, _, j, hj⟩
    obtain ⟨x, _, hx⟩ := (count_ne_zero_iff C _).1 hj
    exact hx (he x)
  simp [phase, rawPhase, phaseCut, hh, ciInf_const]

theorem phase_recovers (C : Config) (hs : C.LatticeSupported) :
    C.phase ∈ Ico 0 (1/2:ℝ) ∧ C.OnHalfLattice C.phase := by
  classical
  obtain ⟨θ, hθ, h⟩ := hs
  by_cases he : ∃ x, C.mult x ≠ 0
  · have hp : C.phase = θ := by rw [phase, rawPhase_eq C hθ h he, if_neg (ne_of_lt hθ.2)]
    simpa [hp] using And.intro hθ h
  · push_neg at he
    rw [phase_empty C he]
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    intro x hx
    exact (hx (he x)).elim

theorem measurable_phaseHit (q : ℚ) : MeasurableSet {C : Config | C.phaseHit q} := by
  classical
  by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < 1/2
  · simp only [phaseHit, hq.1, hq.2, true_and, setOf_exists]
    exact MeasurableSet.iUnion fun j =>
      (measurable_count measurableSet_Ico) (measurableSet_singleton (0 : ℝ≥0∞)).compl
  · have hh : ∀ C : Config, ¬ C.phaseHit q := fun _ h => hq ⟨h.1, h.2.1⟩
    simp [hh]

theorem measurable_phase : Measurable phase := by
  classical
  have hm : Measurable rawPhase := Measurable.iInf fun q =>
    Measurable.ite (measurable_phaseHit q) measurable_const measurable_const
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const hm

end Work2.Model.Config

module

public import Work2.FactorialFibers

@[expose] public section
/-! Paper I §1.1, normalized phase and arbitrary positive spacing.
Adapted from Cheolmin Kim, Work 2 W17, Work2/Suspension.lean,
Cells.lean and FactorialFibers.lean. The phase is in lattice units.
No probability, independence or bounded-occupation hypothesis occurs. -/
noncomputable section
open MeasureTheory Set Work2.Model
open Work2.Model.Config
open scoped ENNReal BigOperators
namespace Mimics

abbrev Counts := ℤ → ℕ

def site (a θ : ℝ) (j : ℤ) : ℝ := a * ((j : ℝ) + θ)

variable {a : ℝ}

theorem site_inj (ha : 0 < a) (θ : ℝ) : Function.Injective (site a θ) := by
  intro i j h
  have h' : (i : ℝ) + θ = j + θ := mul_left_cancel₀ ha.ne' h
  exact_mod_cast add_right_cancel h'

def grid (ha : 0 < a) (θ : ℝ) (N : Counts) : Config where
  mult := Function.extend (site a θ) N (fun _ => 0)
  locallyFinite l r := by
    apply ((Set.finite_Icc (⌊l/a-θ⌋ : ℤ) ⌈r/a-θ⌉).image (site a θ)).subset
    rintro x ⟨hx, hne⟩
    have hex : ∃ j, site a θ j = x := by
      by_contra h
      exact hne (Function.extend_apply' N _ _ h)
    obtain ⟨j, rfl⟩ := hex
    refine ⟨j, ⟨?_, ?_⟩, rfl⟩
    · apply Int.floor_le_iff.mpr
      have h : l/a ≤ j + θ := (div_le_iff₀' ha).mpr hx.1
      linarith
    · apply Int.le_ceil_iff.mpr
      have h : (j:ℝ) + θ ≤ r/a := (le_div_iff₀' ha).mpr hx.2
      linarith

@[simp] theorem grid_at (ha : 0 < a) (θ : ℝ) (N : Counts) (j : ℤ) :
    (grid ha θ N).mult (site a θ j) = N j :=
  (site_inj ha θ).extend_apply N (fun _ => 0) j

theorem grid_off (ha : 0 < a) (θ : ℝ) (N : Counts) {x : ℝ}
    (h : x ∉ range (site a θ)) : (grid ha θ N).mult x = 0 :=
  Function.extend_apply' N (fun _ => 0) x h

theorem grid_simple_iff (ha : 0 < a) (θ : ℝ) (N : Counts) :
    (grid ha θ N).Simple ↔ ∀ j, N j ≤ 1 := by
  constructor
  · intro h j
    simpa using h (site a θ j)
  · intro h x
    by_cases hx : x ∈ range (site a θ)
    · obtain ⟨j,rfl⟩ := hx
      simpa using h j
    · rw [grid_off ha θ N hx]
      exact Nat.zero_le _

theorem grid_count (ha : 0 < a) (θ : ℝ) (N : Counts) (s : Set ℝ) :
    (grid ha θ N).count s = ∑' j : ℤ, s.indicator (fun _ => (N j : ℝ≥0∞)) (site a θ j) := by
  classical
  let f := fun x => if x ∈ s then ((grid ha θ N).mult x : ℝ≥0∞) else 0
  have hf : Function.support f ⊆ range (site a θ) := by
    intro x hx
    by_contra h
    exact hx (by simp [f, grid_off ha θ N h])
  change ∑' x, f x = _
  rw [← (site_inj ha θ).tsum_eq hf]
  apply tsum_congr
  intro j
  simp [f, Set.indicator]

theorem grid_measurable (ha : 0 < a) :
    Measurable (fun p : ℝ × Counts => grid ha p.1 p.2) := by
  apply (Config.measurable_iff_countingMeasure _).mpr
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Config.countingMeasure_apply _ hs, grid_count]
  apply Measurable.tsum
  intro j
  simp only [Set.indicator]
  apply Measurable.ite
  · exact hs.preimage (by unfold site; fun_prop)
  · exact (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp
      ((measurable_pi_apply j).comp measurable_snd)
  · exact measurable_const

def cell (a : ℝ) (j : ℤ) : Set ℝ := Ico (a * j) (a * (j + 1 : ℝ))

theorem site_mem_cell_iff (ha : 0 < a) {θ : ℝ} (hθ : θ ∈ Ico (0:ℝ) 1) (i j : ℤ) :
    site a θ i ∈ cell a j ↔ i = j := by
  obtain ⟨h0,h1⟩ := hθ
  simp only [site, cell, mem_Ico, mul_le_mul_iff_right₀ ha, mul_lt_mul_iff_right₀ ha]
  constructor
  · rintro ⟨hl,hr⟩
    have h₁ : (i : ℝ) < j + 1 := by linarith
    have h₂ : (j : ℝ) < i + 1 := by linarith
    have h₃ : i < j + 1 := by exact_mod_cast h₁
    have h₄ : j < i + 1 := by exact_mod_cast h₂
    omega
  · rintro rfl
    constructor <;> linarith

theorem count_cell (ha : 0 < a) {θ : ℝ} (hθ : θ ∈ Ico (0:ℝ) 1)
    (N : Counts) (j : ℤ) : (grid ha θ N).count (cell a j) = (N j : ℝ≥0∞) := by
  classical
  rw [grid_count, tsum_eq_single j]
  · simp [Set.indicator, site_mem_cell_iff ha hθ]
  · intro i hij
    simp [Set.indicator, site_mem_cell_iff ha hθ, hij]

def readCounts (a : ℝ) (C : Config) : Counts :=
  fun j => ⌊C.realCount (cell a j)⌋₊

theorem readCounts_measurable (a : ℝ) : Measurable (readCounts a) :=
  Measurable.of_eval fun j =>
    (Config.measurable_realCount (s := cell a j) measurableSet_Ico).nat_floor

theorem read_grid (ha : 0 < a) {θ : ℝ} (hθ : θ ∈ Ico (0:ℝ) 1) (N : Counts) :
    readCounts a (grid ha θ N) = N := by
  funext j
  simp [readCounts, realCount, count_cell ha hθ]

theorem translate_grid (ha : 0 < a) (θ t : ℝ) (N : Counts) :
    (grid ha θ N).translate t = grid ha (θ + t / a) N := by
  apply Config.countingMeasure_injective
  ext s hs
  rw [Config.countingMeasure_apply _ hs, Config.countingMeasure_apply _ hs,
    Config.count_translate, grid_count, grid_count]
  apply tsum_congr
  intro j
  have h : site a θ j + t = site a (θ + t / a) j := by
    unfold site
    rw [← add_assoc, mul_add a _ (t / a), mul_div_cancel₀ t ha.ne']
  classical
  change (if site a θ j + t ∈ s then (N j : ℝ≥0∞) else 0) = _
  simp [h, Set.indicator]

end Mimics

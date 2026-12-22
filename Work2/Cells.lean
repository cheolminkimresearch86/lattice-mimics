module

public import Work2.Model
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-! The occupation sequence can be read off fixed cells. The reconstruction uses
one common phase, including configurations with arbitrarily large multiplicities. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Work2.Model
namespace Config

def halfCell (j : ℤ) : Set ℝ := Ico ((j : ℝ) / 2) ((j : ℝ) / 2 + 1/2)

def occupation (C : Config) (j : ℤ) : ℕ := ⌊C.realCount (halfCell j)⌋₊

theorem site_mem_halfCell_iff {θ : ℝ} (hθ : θ ∈ Ico 0 (1/2 : ℝ)) (i j : ℤ) :
    θ + (i : ℝ)/2 ∈ halfCell j ↔ i = j := by
  obtain ⟨ha, hb⟩ := hθ
  change ((j : ℝ)/2 ≤ θ + i/2 ∧ θ + i/2 < j/2 + 1/2) ↔ _
  constructor
  · rintro ⟨hl, hr⟩
    have h₁ : (j : ℝ) < i + 1 := by linarith
    have h₂ : (i : ℝ) < j + 1 := by linarith
    have h₃ : j < i + 1 := by exact_mod_cast h₁
    have h₄ : i < j + 1 := by exact_mod_cast h₂
    omega
  · rintro rfl
    constructor <;> linarith

theorem count_halfCell (C : Config) {θ : ℝ} (hθ : θ ∈ Ico 0 (1/2 : ℝ))
    (hs : C.OnHalfLattice θ) (j : ℤ) :
    C.count (halfCell j) = (C.mult (θ + (j : ℝ)/2) : ℝ≥0∞) := by
  classical
  unfold count
  rw [tsum_eq_single (θ + (j : ℝ)/2)]
  · simp [(site_mem_halfCell_iff hθ j j).2 rfl]
  · intro x hx
    by_cases hm : C.mult x = 0
    · simp [hm]
    · obtain ⟨i, rfl⟩ := hs x hm
      have hij : i ≠ j := by rintro rfl; exact hx rfl
      simp [(site_mem_halfCell_iff hθ i j).not.2 hij]

theorem realCount_halfCell (C : Config) {θ : ℝ} (hθ : θ ∈ Ico 0 (1/2 : ℝ))
    (hs : C.OnHalfLattice θ) (j : ℤ) :
    C.realCount (halfCell j) = (C.mult (θ + (j : ℝ)/2) : ℝ) := by
  simp [realCount, count_halfCell C hθ hs]

theorem occupation_eq_mult (C : Config) {θ : ℝ} (hθ : θ ∈ Ico 0 (1/2 : ℝ))
    (hs : C.OnHalfLattice θ) (j : ℤ) :
    C.occupation j = C.mult (θ + (j : ℝ)/2) := by
  simp [occupation, realCount_halfCell C hθ hs]

theorem simple_iff_occupation (C : Config) (hs : C.LatticeSupported) :
    (∀ x, C.mult x ≤ 1) ↔ ∀ j, C.occupation j ≤ 1 := by
  obtain ⟨θ, hθ, h⟩ := hs
  constructor
  · intro ho j
    simpa [occupation_eq_mult C hθ h] using ho (θ + (j : ℝ)/2)
  · intro ho x
    by_cases hz : C.mult x = 0
    · simp [hz]
    · obtain ⟨j, rfl⟩ := h x hz
      simpa [occupation_eq_mult C hθ h] using ho j

theorem measurable_occupation : Measurable occupation := by
  apply measurable_pi_lambda
  intro j
  exact (measurable_realCount measurableSet_Ico).nat_floor

theorem occupation_translate (C : Config) (j k : ℤ) :
    (C.translate ((k:ℝ)/2)).occupation j = C.occupation (j-k) := by
  unfold occupation realCount
  rw [count_translate]
  have h : (fun x : ℝ => x + (k:ℝ)/2) ⁻¹' halfCell j = halfCell (j-k) := by
    ext x
    change ((j:ℝ)/2 ≤ x+k/2 ∧ x+k/2 < j/2+1/2) ↔
      ((↑(j-k) : ℝ)/2 ≤ x ∧ x < (↑(j-k) : ℝ)/2+1/2)
    push_cast
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith
  rw [h]

end Config

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem occupation_stationary (hX : Measurable X) (hs : Stationary P X) (k : ℤ) :
    P.map (fun ω j => (X ω).occupation (j-k)) = P.map (fun ω => (X ω).occupation) := by
  have hm : Measurable (fun ω => (X ω).translate ((k:ℝ)/2)) := (Config.measurable_translate ((k:ℝ)/2)).comp hX
  have he := congrArg (Measure.map Config.occupation) (hs ((k:ℝ)/2))
  rw [Measure.map_map Config.measurable_occupation hm,
      Measure.map_map Config.measurable_occupation hX] at he
  convert he using 2
  · funext ω j
    exact (Config.occupation_translate (X ω) j k).symm
  · rfl

theorem occupation_mean (hu : UnitIntensity P X)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (j : ℤ) :
    (∫ ω, ((X ω).occupation j : ℝ) ∂P) = 1/2 := by
  have he : (fun ω => ((X ω).occupation j : ℝ)) =ᵐ[P]
      (fun ω => (X ω).realCount (Config.halfCell j)) := by
    filter_upwards [hl] with ω h
    obtain ⟨θ, hθ, h⟩ := h
    rw [Config.occupation_eq_mult _ hθ h, Config.realCount_halfCell _ hθ h]
  rw [integral_congr_ae he]
  unfold Config.halfCell
  rw [hu _ _ (by linarith)]
  ring

end Work2.Model

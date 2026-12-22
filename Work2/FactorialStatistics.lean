module

public import Work2.FactorialSummability
public import Work2.OccupationLaw
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Grouped factorial statistics, with the actual measurable grid phase. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace Work2.Model
open Config

def patternMultiplicity {n : ℕ} (N : ℤ → ℕ) (s : Fin n → ℤ) : ℕ :=
  ∏ j : range s, (N j.val).descFactorial (Nat.card {i : Fin n // s i = j.val})

def patternTerm {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (s : Fin n → ℤ) (C : Config) : ℂ :=
  patternMultiplicity C.occupation s • F (fun i => C.phase + (s i:ℝ)/2)

theorem measurable_patternMultiplicity {n : ℕ} (s : Fin n → ℤ) :
    Measurable (fun N => patternMultiplicity N s) := by
  let g : (range s → ℕ) → ℕ := fun t => ∏ j : range s, (t j).descFactorial
    (Nat.card {i : Fin n // s i = j.val})
  have hm : Measurable (fun N : ℤ → ℕ => fun j : range s => N j.val) :=
    Measurable.of_eval (fun j => measurable_pi_apply j.val)
  exact (measurable_of_countable g).comp hm

theorem measurable_patternTerm {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (s : Fin n → ℤ) :
    Measurable (patternTerm F s) := by
  have hm := (measurable_patternMultiplicity s).comp measurable_occupation
  have hx : Measurable (fun C : Config => fun i => C.phase + (s i:ℝ)/2) :=
    Measurable.of_eval fun _ => measurable_phase.add_const _
  exact hm.smul (F.continuous.measurable.comp hx)

theorem patternMultiplicity_le_sum_powers {n : ℕ} (hn : 0 < n) (N : ℤ → ℕ) (s : Fin n → ℤ) :
    patternMultiplicity N s ≤ ∑ i, (N (s i)) ^ n := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨k,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => N (s i)) Finset.univ_nonempty
  let E := {l : Fin n ↪ GridLabels N // SitePattern N l = s}
  let inject (l : E) (i : Fin n) : Fin (N (s k)) :=
    ⟨(l.val i).2.val, by
      have h := (l.val i).2.isLt
      change (l.val i).2.val < N ((SitePattern N l.val) i) at h
      rw [l.property] at h
      exact h.trans_le (hmax i (Finset.mem_univ _))⟩
  have hinj : Function.Injective inject := by
    intro l u he
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    have eq := (congrFun l.property i).trans (congrFun u.property i).symm
    apply Sigma.ext eq
    apply (Fin.heq_ext_iff (congrArg N eq)).mpr
    exact congrArg Fin.val (congrFun he i)
  calc
    patternMultiplicity N s = Nat.card E := (pattern_card N s).symm
    _ ≤ Nat.card (Fin n → Fin (N (s k))) := Nat.card_le_card_of_injective inject hinj
    _ = (N (s k))^n := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Finset.single_le_sum (f := fun i => (N (s i))^n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem ae_hasSum_patternTerms (hX : Measurable X) (hu : UnitIntensity P X)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) :
    ∀ᵐ ω ∂P, HasSum (fun s => patternTerm F s (X ω)) ((X ω).factorialSum F) := by
  filter_upwards [hl, ae_summable_factorials hX hu] with ω hω hs
  have hp := (X ω).phase_recovers hω
  exact hasSum_factorialSum_lattice (X ω) hp.1 hp.2 F (hs n F)

theorem aeStronglyMeasurable_factorial (hX : Measurable X) (hu : UnitIntensity P X)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) :
    AEStronglyMeasurable (fun ω => (X ω).factorialSum F) P :=
  aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (Fin n → ℤ)))
    (fun t => (t.stronglyMeasurable_sum (fun s _ => ((measurable_patternTerm F s).comp hX).stronglyMeasurable)).aestronglyMeasurable)
    (by
      filter_upwards [ae_hasSum_patternTerms hX hu hl F] with ω hω
      simp only [Finset.sum_apply, Function.comp_apply]
      exact hω)

#print axioms patternMultiplicity_le_sum_powers
#print axioms ae_hasSum_patternTerms
#print axioms aeStronglyMeasurable_factorial
end Work2.Model

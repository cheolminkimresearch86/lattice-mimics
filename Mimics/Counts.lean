module

public import Mimics.Targets
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
/-! Finite label counts even for configurations outside any grid.
Adapted from W17 W8CellMoment and the algebraic inequality in W9LocalMoments. -/
noncomputable section
open MeasureTheory Set Classical Work2.Model
open scoped ENNReal
namespace Mimics

def labelsIn (C : Config) (s t : ℝ) : Finset C.Label :=
  (C.locallyFinite s t).toFinset.sigma (fun _ => Finset.univ)

theorem labelsIn_mem (C : Config) (s t : ℝ) (l : C.Label) :
    l ∈ labelsIn C s t ↔ l.1 ∈ Icc s t := by
  simp only [labelsIn, Finset.mem_sigma, Finset.mem_univ, and_true,
    Finite.mem_toFinset, mem_ofPred_eq]
  exact ⟨And.left, fun h => ⟨h,Nat.ne_zero_of_lt l.2.isLt⟩⟩

def localN (C : Config) (s t : ℝ) : ℕ := (labelsIn C s t).card

theorem count_localN (C : Config) (s t : ℝ) :
    C.count (Icc s t) = (localN C s t : ℝ≥0∞) := by
  rw [C.count_eq_labelSum, tsum_eq_sum (s := labelsIn C s t)]
  · simpa only [localN, Finset.sum_const, nsmul_eq_mul, mul_one] using
      (Finset.sum_congr rfl (fun l hl => Set.indicator_of_mem
        ((labelsIn_mem C s t l).mp hl) (fun _ => (1:ℝ≥0∞))))
  · intro l hl
    rw [Set.indicator_of_notMem ((labelsIn_mem C s t l).not.mp hl)]

theorem realCount_localN (C : Config) (s t : ℝ) :
    C.realCount (Icc s t) = (localN C s t : ℝ) := by
  simp [Config.realCount, count_localN]

theorem measurable_localN (s t : ℝ) : Measurable (fun C => localN C s t) := by
  have he : (fun C => localN C s t) = (fun C : Config => ⌊C.realCount (Icc s t)⌋₊) := by
    ext C
    simp [realCount_localN]
  rw [he]
  exact (Config.measurable_realCount measurableSet_Icc).nat_floor

def falling (s t : ℝ) (r : ℕ) (C : Config) : ℝ :=
  ((localN C s t).descFactorial r : ℝ)

theorem measurable_falling (s t : ℝ) (r : ℕ) : Measurable (falling s t r) :=
  (measurable_of_countable (fun n : ℕ => (n.descFactorial r : ℝ))).comp
    (measurable_localN s t)

theorem power_le_falling (n m : ℕ) : (n:ℝ)^m ≤ (2*(m:ℝ))^m+2^m*(n.descFactorial m:ℝ) := by
  by_cases hn : n≤2*m
  · have hh : (n:ℝ)≤2*(m:ℝ) := by exact_mod_cast hn
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hh m).trans (le_add_of_nonneg_right (by positivity))
  · have hn : n≤2*(n+1-m) := by omega
    have hnat : n^m≤2^m*n.descFactorial m := (Nat.pow_le_pow_left hn m).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_left (2^m) (Nat.pow_sub_le_descFactorial n m))
    have h1 : (n:ℝ)^m ≤ 2^m*(n.descFactorial m:ℝ) := by exact_mod_cast hnat
    exact h1.trans (le_add_of_nonneg_left (by positivity))

end Mimics

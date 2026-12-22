module

public import Mimics.CommonLimit

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Work2.Model Filter Topology
open scoped ENNReal
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {ν : Measure ℝ} {J : Measure Joint}
open Pattern
variable {μ : ProbabilityMeasure Deck} {N n m k : ℕ} {I S T : Finset ℤ} {D : Finset Slot}
variable {v : ℕ → ℤ → ℝ} {χ : ℤ → ℝ} {A : ℕ → Finset (Finset ℤ)}

open scoped NNReal
variable {r : ℝ} {b : ℕ → Finset ℤ → ℝ}

def bits (S : Finset ℤ) : Binary.Ω := fun i => decide (i ∈ S)

theorem bits_exact (S : Finset ℤ) : Binary.encode (bits S) = census S.val := by
  funext i
  simp only [Binary.encode,bits,decide_eq_true_eq,census]
  split
  · rename_i hi
    exact ((Multiset.nodup_iff_count_eq_one.mp S.nodup) _ hi).symm
  · rename_i hi
    exact (Multiset.count_eq_zero_of_notMem hi).symm

def part (N : ℕ) (A : ℕ → Finset (Finset ℤ)) (b : ℕ → Finset ℤ → ℝ) : FiniteMeasure Binary.Ω :=
  ⟨∑ n ∈ Icc N (2*N), ∑ S ∈ A n,
      ENNReal.ofReal (b n S) • Measure.dirac (bits S),by
    constructor
    simp only [sum_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr fun _ _ =>
      ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)⟩

theorem part_val : (part N A b : Measure Binary.Ω) =
    ∑ n ∈ Icc N (2*N), ∑ S ∈ A n, ENNReal.ofReal (b n S) • Measure.dirac (bits S) := rfl

theorem part_mass (hb : ∀ n ∈ Icc N (2*N), ∀ S ∈ A n, 0 ≤ b n S) :
    ((part N A b).mass:ℝ) = ∑ n ∈ Icc N (2*N), ∑ S ∈ A n, b n S := by
  rw [←lim_mass,map_measureReal_apply Binary.encode_meas MeasurableSet.univ,Set.preimage_univ,
    measureReal_def]
  simp only [part_val,sum_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)]
  refine sum_congr rfl fun n hn => ?_
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact sum_congr rfl fun S hs => ENNReal.toReal_ofReal (hb n hn S hs)

theorem atom_dom [IsProbabilityMeasure Q] (hn : n ∈ Icc N (2*N)) (hs : S ∈ A n)
    (hb : r ≤ (ensemble Q μ).real (first v A N n S)) (E : Set Counts) :
    (ENNReal.ofReal r • Measure.dirac (bits S)) (Binary.encode ⁻¹' E) ≤
      ensemble Q μ (first v A N n S ∩ (census ∘ returned v A N) ⁻¹' E) := by
  rw [smul_apply,smul_eq_mul,Measure.dirac_apply]
  by_cases h : bits S ∈ Binary.encode ⁻¹' E
  · rw [Set.indicator_of_mem h,Pi.one_apply,mul_one]
    have hu := ENNReal.ofReal_le_ofReal hb
    rw [ofReal_measureReal] at hu
    apply hu.trans
    apply measure_mono
    intro w hw
    refine ⟨hw,?_⟩
    rw [Set.mem_preimage,Function.comp_apply,returns_first hn hs hw,←bits_exact]
    exact h
  · rw [Set.indicator_of_notMem h,mul_zero];exact bot_le

theorem part_le [IsProbabilityMeasure Q]
    (hb : ∀ n ∈ Icc N (2*N), ∀ S ∈ A n, b n S ≤ (ensemble Q μ).real (first v A N n S)) :
    (part N A b : Measure Binary.Ω).map Binary.encode ≤ stopped Q μ v A N := by
  apply Measure.le_iff.mpr
  intro E he
  let W := (census ∘ returned v A N) ⁻¹' E
  have hw : MeasurableSet W := he.preimage stop_meas
  have ht := first_sum (P:=Q) μ v A N hw
  have hh := congrArg ENNReal.ofReal ht
  have rr (Y : Set LabSpace) : ENNReal.ofReal ((ensemble Q μ).real Y) = ensemble Q μ Y :=
    ofReal_measureReal (measure_ne_top _ _)
  simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => measureReal_nonneg),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg),rr] at hh
  rw [Measure.map_apply Binary.encode_meas he,stopped,Measure.map_apply stop_meas he]
  apply le_trans _ (show ensemble Q μ (markedUnion v A N ∩ W) ≤ ensemble Q μ W from
    measure_mono Set.inter_subset_right)
  rw [←hh]
  simp only [part_val,sum_apply]
  exact sum_le_sum fun n hn => sum_le_sum fun S hs => atom_dom hn hs (hb n hn S hs) E

theorem part_cap [IsProbabilityMeasure Q]
    (hb : ∀ n ∈ Icc N (2*N), ∀ S ∈ A n, b n S ≤ (ensemble Q μ).real (first v A N n S)) :
    (part N A b).mass ≤ 1 := by
  have h := part_le hb Set.univ
  rw [Measure.map_apply Binary.encode_meas MeasurableSet.univ,Set.preimage_univ,measure_univ (μ:=stopped Q μ v A N),
    ←FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,←ENNReal.coe_one,ENNReal.coe_le_coe] at h
  exact h

end Mimics.Endpoint

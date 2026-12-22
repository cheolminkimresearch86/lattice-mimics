module

public import Mimics.MaskLeak

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {N k n r : ℕ} {I S W : Finset ℤ}


def trial (χ : ℤ → ℝ) (i : ℤ) : Set LabSpace := Prod.snd ⁻¹' pass χ {(i,0)}

theorem trial_real [IsProbabilityMeasure P] (hμ : Fair μ) {χ : ℤ → ℝ} (hc : ProbCut χ) (i : ℤ) :
    (ensemble P μ).real (trial χ i) = χ i := by
  rw [trial,←map_measureReal_apply measurable_snd (pass_meas _ _),ensemble,Measure.map_snd_prod,
    measure_univ,one_smul,measureReal_def,pass_prob hμ hc,prod_singleton,
    ENNReal.toReal_ofReal (hc.pos i).le]

theorem trial_iff {w : LabSpace} {i : ℤ} {χ : ℤ → ℝ} :
    w ∈ trial χ i ↔ (w.2 (i,0):ℝ) ≤ χ i := by simp [trial,pass]

def missed (K : Mask a B) (n k : ℕ) :=
  ⋃ i ∈ win n, (trial (K.profile (n+k)) i)ᶜ

def excess (K : Mask a B) (n k : ℕ) :=
  ⋃ i : ℤ, if i ∈ win (n+k) then ∅ else trial (K.profile n) i

def faulty (K : Mask a B) (n k : ℕ) := missed K n k ∪ excess K (n+k) k

theorem missed_bound [IsProbabilityMeasure P] (ha : 0 < a) (K : Mask a B) (hμ : Fair μ)
    (n : ℕ) (hk : 0 < k) :
    (ensemble P μ).real (missed K n k) ≤ (win n).card * (K.price / k^6) := by
  have h := (K.valid ha).prob (n+k)
  apply (measureReal_biUnion_finset_le (win n)
    (fun i => (trial (K.profile (n+k)) i)ᶜ)).trans
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [measureReal_compl (show MeasurableSet (trial (K.profile (n+k)) i) from
    (pass_meas _ _).preimage measurable_snd),probReal_univ,
    trial_real hμ h,le_div_iff₀ (by positivity),mul_comm]
  exact K.inside ha hi k

theorem excess_bound [IsProbabilityMeasure P] (ha : 0 < a) (K : Mask a B) (hμ : Fair μ)
    (n : ℕ) (hk : 0 < k) :
    (ensemble P μ).real (excess K n k) ≤ (win n).card * (K.price / k^6) := by
  have h := (K.valid ha).prob n
  apply union_bound
  intro S
  let D := S.filter fun i => i ∉ win (n+k)
  rw [←sum_subset (show D ⊆ S from filter_subset _ _) (by
    intro i hi hx
    have hi' : i ∈ win (n+k) := by_contra fun h => hx (mem_filter.mpr ⟨hi,h⟩)
    simp [hi'])]
  apply le_trans (b:=∑ i ∈ D, K.profile n i)
  · refine le_of_eq (sum_congr rfl fun i hi => ?_)
    rw [ite_eq_right (mem_filter.mp hi).2,trial_real hμ h]
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact K.outside ha fun j h => (mem_filter.mp h).2

theorem faulty_bound [IsProbabilityMeasure P] (ha : 0 < a) (K : Mask a B) (hμ : Fair μ)
    (n : ℕ) (hk : 0 < k) :
    (ensemble P μ).real (faulty K n k) ≤
    (2*(n:ℝ)+1 + (2*((n:ℝ)+k)+1)) * (K.price / k^6) := by
  rw [faulty,add_mul]
  have h := add_le_add (missed_bound (P:=P) ha K hμ n hk) (excess_bound (P:=P) ha K hμ (n+k) hk)
  simp only [card_win,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
  exact (measureReal_union_le _ _).trans h

end Mimics.Pattern

module

public import Mimics.ProjectionTail

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Thin
variable {ι : Type} [DecidableEq ι]

def keep (t : ℕ) (S T : Finset ι) : ℝ :=
  if T ∈ S.powersetCard t then 1 / (S.card.choose t : ℝ) else 0

def ratio (L t u : ℕ) : ℝ := t.descFactorial u / (L.descFactorial u : ℝ)

theorem keep_nonneg (t : ℕ) (S T : Finset ι) : 0 ≤ keep t S T := by
  unfold keep
  split <;> positivity

omit [DecidableEq ι] in
theorem ratio_eq {u t L : ℕ} (hu : u ≤ t) (ht : t ≤ L) :
    ratio L t u = ((L-u).choose (t-u) : ℝ) / (L.choose t : ℝ) := by
  have he : 0 < (L.descFactorial u : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (hu.trans ht)
  have hp : 0 < (L.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  rw [ratio,div_eq_div_iff he.ne' hp.ne']
  exact_mod_cast (show t.descFactorial u * L.choose t =
      (L-u).choose (t-u) * L.descFactorial u by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
      mul_assoc,mul_comm (t.choose u),Nat.choose_mul hu]
    ring)

theorem contained_count {I S : Finset ι} {t : ℕ} (h : I ⊆ S) (hu : I.card ≤ t) :
    ((S.powersetCard t).filter (I ⊆ ·)).card = (S.card-I.card).choose (t-I.card) := by
  rw [← card_sdiff_of_subset h, ← card_powersetCard]
  refine card_bij' (fun T _ => T \ I) (fun U _ => I ∪ U) ?_ ?_ ?_ ?_
  · intro T ht
    obtain ⟨h1,h2⟩ := mem_filter.mp ht
    obtain ⟨hs,he⟩ := mem_powersetCard.mp h1
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hs (Subset.refl _),
      by rw [card_sdiff_of_subset h2,he]⟩
  · intro U hU
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hU
    have hd : Disjoint I U := disjoint_left.mpr fun i hi hu => (mem_sdiff.mp (hs hu)).2 hi
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset h (hs.trans sdiff_subset),
      by rw [card_union_of_disjoint hd,he];omega⟩,subset_union_left⟩
  · intro T ht
    exact union_sdiff_of_subset (mem_filter.mp ht).2
  · intro U hU
    ext x
    have hx : x ∈ U → x ∉ I := fun hx => (mem_sdiff.mp ((mem_powersetCard.mp hU).1 hx)).2
    simp only [mem_sdiff,mem_union]
    tauto

variable [Fintype ι]

theorem keep_sum {S : Finset ι} {t : ℕ} (ht : t ≤ S.card) :
    ∑ T, keep t S T = 1 := by
  have hp : 0 < (S.card.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  unfold keep
  rw [← sum_filter,show univ.filter (· ∈ S.powersetCard t) = S.powersetCard t by ext; simp,
    sum_const,card_powersetCard,nsmul_eq_mul,one_div,mul_inv_cancel₀ hp.ne']

theorem keep_inclusion {S : Finset ι} {t : ℕ} (ht : t ≤ S.card) (I : Finset ι) :
    (∑ T with I ⊆ T, keep t S T) =
      if I ⊆ S then ratio S.card t I.card else 0 := by
  by_cases h : I ⊆ S
  · rw [ite_eq_left h]
    by_cases hu : I.card ≤ t
    · rw [ratio_eq hu ht]
      have hs : (univ.filter (I ⊆ ·)).filter (· ∈ S.powersetCard t) =
          (S.powersetCard t).filter (I ⊆ ·) := by ext; simp [and_comm]
      unfold keep
      rw [← sum_filter,hs,sum_const,contained_count h hu,nsmul_eq_mul]
      ring
    · rw [ratio,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : t < I.card),Nat.cast_zero,
        zero_div]
      refine sum_eq_zero fun T hT => ite_eq_right fun hc => hu ?_
      rw [← (mem_powersetCard.mp hc).2]
      exact card_le_card (mem_filter.mp hT).2
  · rw [ite_eq_right h]
    exact sum_eq_zero fun T hT => ite_eq_right fun hc =>
      h ((mem_filter.mp hT).2.trans (mem_powersetCard.mp hc).1)

end Mimics.Thin

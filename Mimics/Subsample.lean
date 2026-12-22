module

public import Mimics.SubsetLaw

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Thin
variable {ι : Type} [DecidableEq ι]

open Mimics.Cover
variable [Fintype ι] {S : Finset ι} {t L : ℕ} {w : Weight ι}

def subsample (w : Weight ι) (t : ℕ) (T : Finset ι) :=
  ∑ S, w S * keep t S T

structure Fixed (w : Weight ι) (L : ℕ) : Prop where
  nn : ∀ S, 0 ≤ w S
  norm : ∑ S, w S = 1
  rank : ∀ S, w S ≠ 0 → S.card = L

theorem fixed_projection {κ : Type} [Fintype κ] [DecidableEq κ]
    {V : Matrix ι κ ℂ} (hv : V.conjTranspose * V = 1) :
    Fixed (FiniteLaw.weight V) (Fintype.card κ) where
  nn := FiniteLaw.weight_nonneg _
  norm := FiniteLaw.weight_sum _ hv
  rank S h := by
    by_contra hn
    exact h (by simp [FiniteLaw.weight,hn])

theorem exp_subsample (f : Weight ι) :
    (∑ T, subsample w t T * f T) = ∑ S,w S * ∑ T,keep t S T * f T := by
  simp only [subsample,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem fixed_subsample (hw : Fixed w L) (ht : t ≤ L) :
    Fixed (subsample w t) t where
  nn T := sum_nonneg fun _ _ => mul_nonneg (hw.nn _) (keep_nonneg _ _ _)
  norm := by
    unfold subsample
    rw [sum_comm, ← hw.norm]
    refine sum_congr rfl fun S _ => ?_
    rw [← mul_sum]
    by_cases h : w S = 0
    · simp [h]
    · rw [keep_sum (ht.trans_eq (hw.rank S h).symm),mul_one]
  rank T h := by
    by_contra he
    exact h (sum_eq_zero fun S _ => by simp [keep,he])

theorem exact_inclusion (hw : Fixed w L) (ht : t ≤ L) (I : Finset ι) :
    (∑ T with I ⊆ T, subsample w t T) = ratio L t I.card * ∑ S with I ⊆ S, w S := by
  unfold subsample
  rw [sum_comm,sum_filter,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum]
  by_cases h : w S = 0
  · simp [h]
  · have he := hw.rank S h
    rw [keep_inclusion (ht.trans_eq he.symm),he]
    split <;> ring

theorem subsample_weight (hw : Fixed w L) (T : Finset ι) :
    subsample w t T =
      if T.card = t then (∑ S with T ⊆ S, w S) / (L.choose t : ℝ) else 0 := by
  unfold subsample
  by_cases hc : T.card = t
  · rw [ite_eq_left hc,sum_filter,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro S _
    by_cases h : w S = 0
    · simp [h]
    · simp [keep,hc,hw.rank S h,div_eq_mul_inv]
  · simp [keep,hc]

theorem projection_subsample {κ : Type} [Fintype κ] [DecidableEq κ]
    {V : Matrix ι κ ℂ} (hv : V.conjTranspose * V = 1) (T : Finset ι) (hc : T.card = t) :
    (subsample (FiniteLaw.weight V) t T : ℂ) = FiniteLaw.minor (V * V.conjTranspose) T /
      ((Fintype.card κ).choose t : ℂ) := by
  rw [subsample_weight (fixed_projection hv),ite_eq_left hc,Complex.ofReal_div,
    Complex.ofReal_natCast,FiniteLaw.weight_inclusion V hv]

end Mimics.Thin

module

public import Mimics.GapMass

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Mimics.Gaps
variable {a : ℝ} {P : Measure Counts}

theorem rho_expansion (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) :
    rho P = ∑' n, select (fun j => ¬ Odd j) (p P) n := by
  have hs : Summable fun n => P.real (gap n) := (summable_nat_add_iff 1).mp
    (p_mass ha hp).summable
  exact odd_shift hs

theorem rho_pos (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) : 0 < rho P := by
  rw [rho_expansion ha hp]
  refine (select_sum _ (p_mass ha hp).summable).tsum_pos (fun i => ?_) 0 ?_
  · unfold select
    split
    · exact (p_pos ha hp i).le
    · exact le_rfl
  · simpa [select] using p_pos ha hp 0

theorem rho_lt (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) : rho P < a := by
  have hs := (p_mass ha hp).summable
  have ht := parity_split hs
  rw [(p_mass ha hp).tsum_eq, ← rho_expansion ha hp] at ht
  have ho : 0 < ∑' n, select Odd (p P) n := by
    refine (select_sum _ hs).tsum_pos (fun i => ?_) 1 ?_
    · unfold select
      split
      · exact (p_pos ha hp i).le
      · exact le_rfl
    · simpa [select] using p_pos ha hp 1
  linarith

theorem threshold_odd (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) :
    threshold P = ∑' n, select Odd (b P) n := by
  have hb := (b_mass ha hp).summable
  have ht := parity_split hb
  rw [(b_mass ha hp).tsum_eq] at ht
  have hr : rho P = (∑' n, select (fun j => ¬ Odd j) (b P) n) -
      (∑' n, select Odd (b P) n) := by
    rw [rho_expansion ha hp,odd_shift hb, ← (select_sum _ hb).tsum_sub
      (select_sum _ ((summable_nat_add_iff 1).mpr hb))]
    apply tsum_congr
    intro i
    by_cases hi : Odd i <;> simp [select,hi,p_eq hp]
  unfold threshold
  linarith

theorem threshold_alternating (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) :
    threshold P = ∑' n : ℕ, (-1:ℝ)^n * V P (n+1) := by
  have hv : Summable (V P) := vac_summable ha hp
  have ht := (summable_nat_add_iff 1).mpr hv
  have he : (∑' n, select Odd (b P) n) =
      (∑' n, select Odd (V P) n) - (∑' n, select Odd (fun j => V P (j+1)) n) := by
    rw [← (select_sum _ hv).tsum_sub (select_sum _ ht)]
    apply tsum_congr
    intro i
    by_cases hi : Odd i <;> simp [select,hi,b_eq hp]
  rw [threshold_odd ha hp, he, odd_shift hv,
    ← (select_sum _ ht).tsum_sub (select_sum _ ht)]
  apply tsum_congr
  intro n
  rcases Nat.even_or_odd n with h|h
  · simp [select,h.neg_one_pow, Nat.not_odd_iff_even.mpr h]
  · simp [select,h.neg_one_pow,h]

theorem threshold_lt (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) :
    threshold P < 1-a := by
  have hb := (b_mass ha hp).summable
  have ht := hb.tsum_eq_zero_add
  rw [(b_mass ha hp).tsum_eq,b_zero hp] at ht
  rw [threshold_odd ha hp,odd_shift hb,sub_eq_of_eq_add' ht]
  have hs := (summable_nat_add_iff 1).mpr hb
  refine Summable.tsum_lt_tsum (i := 1) ?_ ?_ (select_sum _ hs) hs
  · intro i
    by_cases hi : Odd i <;> simp [select,hi,(b_pos ha hp (i+1)).le]
  · simpa [select] using b_pos ha hp 2

theorem strict (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) :
    max 0 (2*a-1) < rho P ∧ rho P < a := by
  have ht := threshold_lt ha hp
  unfold threshold at ht
  exact ⟨max_lt (rho_pos ha hp) (by linarith),rho_lt ha hp⟩

theorem boundary {B : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P)
    (he : a*(1+B) = 1) : threshold P < a*B := by
  linarith [threshold_lt ha hp]

end Mimics.Gaps

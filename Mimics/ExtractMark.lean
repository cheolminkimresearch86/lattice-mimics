module

public import Mimics.AtomTransfer
public import Mimics.MarkWindow

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {D I S W : Finset ℤ} {Y E : Multiset ℤ} {U : ℤ → ℝ} {j : ℤ}

variable {P Q : Measure (Multiset ℤ)} {f g : Multiset ℤ → ℝ}

def slice (k : ℕ) (U : ℤ → ℝ) (z : ℝ) (Y : Multiset ℤ) :=
  if k ≤ Y.card then z^(Y.card-k) * (Y.map U).prod else 0

theorem slice_zero (k : ℕ) (U : ℤ → ℝ) :
    slice k U 0 = marked k U := by
  funext Y
  by_cases h : Y.card = k
  · simp [slice,marked,h]
  by_cases hk : k ≤ Y.card
  · simp [slice,marked,h,hk,zero_pow (show Y.card-k ≠ 0 by omega)]
  · simp [slice,marked,h,hk]

theorem slice_rec (k : ℕ) (U : ℤ → ℝ) (z : ℝ) (Y : Multiset ℤ) :
    slice k U z Y = marked k U Y + z * slice (k+1) U z Y := by
  rcases lt_trichotomy Y.card k with h|h|h
  · simp [slice,marked,h.ne,not_le.mpr h,show ¬k+1 ≤ Y.card by omega]
  · simp [slice,marked,h]
  · have hh : Y.card-k = Y.card-(k+1)+1 := by omega
    simp only [slice,marked,h.le,h.ne',ite_true,ite_false,zero_add,
      show k+1 ≤ Y.card from h,hh,pow_succ']
    ring

def small (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem small_mem (n : ℕ) : small n ∈ Set.Ioc (0:ℝ) 1 := by
  unfold small
  exact ⟨by positivity,div_le_self zero_le_one (by simp)⟩

theorem slice_bound (k : ℕ) (U : ℤ → ℝ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (Y : Multiset ℤ) : ‖slice k U z Y‖ ≤ ‖slice 0 U 1 Y‖ := by
  simp only [slice,Nat.zero_le,ite_true,one_pow,one_mul]
  split
  · rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hz.1 _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hz.1 hz.2)
  · rw [norm_zero]; exact norm_nonneg _

theorem at_zero (k : ℕ) (U : ℤ → ℝ) (hi : Integrable (slice 0 U 1) P) :
    Integrable (marked k U) P ∧
      Tendsto (fun n => ∫ Y, slice k U (small n) Y ∂P) atTop
        (𝓝 (∫ Y, marked k U Y ∂P)) := by
  rw [←slice_zero]
  refine ⟨hi.mono (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ (slice_bound k U ⟨le_rfl,zero_le_one⟩)),?_⟩
  apply tendsto_integral_of_dominated_convergence _ (fun n =>
    (measurable_of_countable _).aestronglyMeasurable) hi.norm
    (fun n => ae_of_all _ (slice_bound k U ⟨(small_mem n).1.le,(small_mem n).2⟩))
  refine ae_of_all _ fun Y => ?_
  have ht : Tendsto small atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases h : k ≤ Y.card
  · simp only [slice,h,ite_true]
    exact (ht.pow _).mul tendsto_const_nhds
  simp [slice,h]

theorem extract (h : ∀ z : ℝ, 0 < z → Same P Q (slice 0 U z)) (k : ℕ) :
    Same P Q (marked k U) := by
  have he (l) (hl : ∀ z : ℝ, 0 < z → Same P Q (slice l U z)) :
      Same P Q (marked l U) := by
    obtain ⟨hp,ht⟩ := at_zero l U (h 1 one_pos).1
    obtain ⟨hq,hs⟩ := at_zero l U (h 1 one_pos).2.1
    exact ⟨hp,hq,tendsto_nhds_unique (ht.congr
      (fun n => (hl _ (small_mem n).1).2.2)) hs⟩
  apply he
  induction k with
  | zero => exact h
  | succ k ih =>
    intro z hz
    have hm := he k ih
    have hs : Same P Q (fun Y => slice k U z Y - marked k U Y) :=
      ⟨(ih z hz).1.sub hm.1,(ih z hz).2.1.sub hm.2.1,by
        rw [integral_sub (ih z hz).1 hm.1,integral_sub (ih z hz).2.1 hm.2.1,
          hm.2.2,(ih z hz).2.2]⟩
    convert hs.div z using 1
    funext Y
    rw [slice_rec k,add_sub_cancel_left,mul_div_cancel_left₀ _ hz.ne']

end Mimics.Pattern

module

public import Mimics.RingCount

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

theorem ring_bounds (hn : N ≤ n) (hk : (K:ℝ) ≤ √(N:ℝ)) (hd : 1 ≤ d)
    (hj : InRing N d j) :
    1 ≤ j ∧ j+j ≤ Cuts.len n ∧ gridline K (2*j) ≤ radius n K ∧
      gridline K (2*j) ≤ 3*(j:ℝ) ∧ 4*d ≤ gridline K j ∧ √(N:ℝ) ≤ gridline K j := by
  obtain ⟨h1,h2,h3⟩ := hj
  have hh : 1 ≤ j := by exact_mod_cast (show (1:ℝ) ≤ j by linarith)
  have h4 : 2*(j:ℝ) ≤ n := by exact_mod_cast (show 2*j ≤ n by omega)
  refine ⟨hh,by unfold Cuts.len;omega,?_⟩
  unfold gridline radius
  push_cast
  have ht := Nat.cast_nonneg (α:=ℝ) K
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem ordered_interval (hf : IntervalIntegrable f volume p q)
    (hp : p ≤ x) (hxy : x ≤ y) (hq : y ≤ q) : IntervalIntegrable f volume x y := by
  apply hf.mono_set
  rw [Set.uIcc_of_le (hp.trans (hxy.trans hq)), Set.uIcc_of_le hxy]
  exact Set.Icc_subset_Icc hp hq

theorem sum_lower (hf : IntervalIntegrable f volume 0 T)
    (ht : 0 ≤ T) (hn : ∀ u ∈ Set.Icc 0 T, 0 ≤ f u)
    (r : ℕ → ℝ) (hm : ∀ i < m, 0 ≤ r i ∧ r i ≤ r (i+1) ∧ r (i+1) ≤ T ∧
      A ≤ ∫ u in r i..r (i+1), f u) :
    (m:ℝ)*A ≤ ∫ u in (0:ℝ)..T, f u := by
  by_cases h : m = 0
  · rw [h,Nat.cast_zero,zero_mul];exact intervalIntegral.integral_nonneg ht hn
  have hr := (hm 0 (by omega)).1
  have hs : r m ≤ T := by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using
    (hm (m-1) (by omega)).2.2.1
  have hu : r 0 ≤ r m := by
    suffices ∀ j ≤ m, r 0 ≤ r j from this m le_rfl
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (ih (by omega)).trans (hm j hj).2.1
  apply le_trans _ (intervalIntegral.integral_mono_interval hr hu hs ?_ hf)
  · rw [← intervalIntegral.sum_integral_adjacent_intervals (a:=r) (n:=m)
      (fun i hi => ordered_interval hf (hm i hi).1 (hm i hi).2.1 (hm i hi).2.2.1)]
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.range m) (fun i hi => (hm i (mem_range.mp hi)).2.2.2)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=T))] with u hu
  exact hn u ⟨hu.1.le,hu.2⟩

theorem rings_integral (hn : N ≤ n) (hN : 1 ≤ N) (hk : (K:ℝ) ≤ √(N:ℝ)) (hd : 1 ≤ d)
    (ha : 0 ≤ A) (hf : IntervalIntegrable f volume 0 (2*radius n K))
    (hu : ∀ u ∈ Set.Icc 0 (2*radius n K), 0 ≤ f u)
    (hg : ∀ j, InRing N d j → A ≤ ∫ u in gridline K j..gridline K (2*j), f u) :
    (Cuts.ell N d - 13)/2*A ≤ ∫ u in (0:ℝ)..2*radius n K, f u := by
  obtain ⟨m,hh,hb⟩ := limit_index hd N
  have hr := positive_radius n K
  apply (mul_le_mul_of_nonneg_right
    (show (Cuts.ell N d - 13)/2 ≤ m by linarith [log_rings hd hN hb]) ha).trans
  apply sum_lower hf (by positivity) hu (fun i => gridline K (ringIndex N d i))
  intro i hi
  rw [double_index]
  exact ⟨by unfold gridline;positivity,grid_le (by omega) K,
    (ring_bounds hn hk hd (hh i hi)).2.2.1.trans (by linarith),hg _ (hh i hi)⟩

end Mimics.Endpoint

module

public import Mimics.MarkBlocks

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

def success (K : Mask a B) (n : ℕ) (j : ℤ) :=
  if j ∈ win n then K.profile n j else 1 - K.profile n j

def lossAt (K : Mask a B) (n : ℕ) (j d : ℤ) :=
  if (j ∈ win n ↔ j-d ∈ win n) then 0 else K.p d

variable (K : Mask a B)

theorem loss_sum (n : ℕ) (j : ℤ) : HasSum (lossAt K n j) (1-success K n j) := by
  have h : HasSum (fun d => if j-d ∈ win n then K.p d else 0) (K.profile n j) := by
    apply (Equiv.subLeft j).hasSum_iff.mp
    change HasSum (fun i => if j-(j-i) ∈ win n then K.p (j-i) else 0) _
    simp only [sub_sub_cancel]
    have ht : HasSum (fun i => if i ∈ win n then K.p (j-i) else 0)
        (∑ i ∈ win n, if i ∈ win n then K.p (j-i) else 0) :=
      hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right hi
    rwa [sum_congr rfl (fun i hi => ite_eq_left hi)] at ht
  by_cases hj : j ∈ win n
  · rw [success,ite_eq_left hj]
    refine (K.norm.sub h).congr_fun fun d => ?_
    by_cases hd : j-d ∈ win n <;> simp [lossAt,hj,hd]
  · rw [success,ite_eq_right hj,sub_sub_cancel]
    refine h.congr_fun fun d => ?_
    by_cases hd : j-d ∈ win n <;> simp [lossAt,hj,hd]

theorem success_floor (n : ℕ) (j : ℤ) : K.p 0 ≤ success K n j := by
  have h := (K.norm.sub (loss_sum K n j))
  rw [sub_sub_cancel] at h
  have ht := (h.summable.le_tsum 0 (fun i _ => by
    simp only [lossAt];split
    · exact sub_nonneg.mpr (K.pos _).le
    · exact sub_nonneg.mpr le_rfl)).trans_eq h.tsum_eq
  simpa [lossAt] using ht

theorem boundary_sites (n : ℕ) (d : ℤ) (I : Finset ℤ) :
    (I.filter fun j => ¬(j ∈ win n ↔ j-d ∈ win n)).card ≤ 4*d.natAbs := by
  let k := (d.natAbs:ℤ)
  let U := Ico (-(n:ℤ)-k) (-n+k)
  let V := Ioc ((n:ℤ)-k) (n+k)
  have hs : (I.filter fun j => ¬(j ∈ win n ↔ j-d ∈ win n)) ⊆ U ∪ V := by
    intro j
    simp only [mem_filter,mem_win,U,V,mem_union,mem_Ico,mem_Ioc,k]
    omega
  apply (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  simp only [U,V,Int.card_Ico,Int.card_Ioc,k];omega

theorem loss_column (n : ℕ) (I : Finset ℤ) (d : ℤ) :
    ∑ j ∈ I, lossAt K n j d ≤ 4*K.moment d := by
  have ht : (d.natAbs:ℝ) ≤ |(d:ℝ)|^6 := by
    rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
    by_cases hd : d.natAbs = 0
    · simp [hd]
    · exact le_self_pow₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd)) (by norm_num)
  have he : ∑ j ∈ I, lossAt K n j d = ∑ _j ∈ I.filter (fun j => ¬(j ∈ win n ↔ j-d ∈ win n)), K.p d := by
    rw [sum_filter]
    exact sum_congr rfl fun j _ => by simp [lossAt]
  rw [he,sum_const,nsmul_eq_mul,Mask.moment,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (K.pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4))
  exact_mod_cast boundary_sites n d I

theorem loss_budget (ha : 0 < a) (n : ℕ) (I : Finset ℤ) :
    ∑ j ∈ I, (1-success K n j) ≤ 4*K.price := by
  have h := hasSum_sum (s:=I) fun j _ => loss_sum K n j
  have hg : HasSum K.moment K.price := (K.band.sixth ha).hasSum
  exact hasSum_le (loss_column K n I) h (hg.mul_left 4)

def survival (K : Mask a B) := exp (-(4*K.price)/K.p 0)

theorem success_prod (ha : 0 < a) (n : ℕ) (I : Finset ℤ) :
    survival K ≤ ∏ j ∈ I, success K n j := by
  have h0 := K.pos 0
  have hp (j) := h0.trans_le (success_floor K n j)
  have he (j) : -(1-success K n j)/K.p 0 ≤ log (success K n j) := by
    have h1 := log_le_sub_one_of_pos (inv_pos.mpr (hp j))
    rw [log_inv] at h1
    have h2 : success K n j ≤ 1 := by
      have ht := loss_sum K n j
      exact sub_nonneg.mp (ht.tsum_eq ▸ tsum_nonneg fun d => by
        unfold lossAt;split;exact le_rfl;exact (K.pos _).le)
    have h3 := div_le_div_of_nonneg_left (sub_nonneg.mpr h2) h0 (success_floor K n j)
    rw [sub_div,one_div,div_self (hp j).ne'] at h3
    rw [neg_div];linarith
  rw [survival,←log_le_log_iff (exp_pos _) (prod_pos fun i _ => hp i),
    log_exp,log_prod (fun i _ => (hp i).ne')]
  apply le_trans _ (sum_le_sum fun j (_ : j ∈ I) => he j)
  rw [←sum_div,sum_neg_distrib]
  exact div_le_div_of_nonneg_right (neg_le_neg (loss_budget K ha n I)) h0.le

end Mimics.Endpoint

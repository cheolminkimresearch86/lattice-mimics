module

public import Mimics.SlotOrders

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {T : Finset Slot} {χ : ℤ → ℝ}

open Work2.Model.Config
variable {N : Counts} {r : ℕ} {F U : ℤ → ℝ} {θ : ℝ}

open Work2.W8

def weight (F : ℤ → ℝ) (T : Finset Slot) : ℝ := ∏ l ∈ T, F l.1

def entry (F : ℤ → ℝ) (T : Finset Slot) : Counts → ℝ :=
  (live T).indicator (fun _ => weight F T)

theorem order_sum (N : Counts) (r : ℕ) (F : ℤ → ℝ) (A : Batch r) :
    (∑' x : Row N A, ∏ i, F (x.val i).1) =
      (r.factorial:ℝ) * entry F A.val N := by
  by_cases h : N ∈ live A.val
  · let e := Equiv.ofBijective _ (enumerate_bij h)
    let _ := Fintype.ofEquiv _ e.symm
    have he (x : Row N A) : (∏ i, F (x.val i).1) = weight F A.val := by
      unfold weight
      rw [←show (batch x.val).val = A.val from congrArg Subtype.val x.property]
      exact (prod_map univ (x.val.trans (slotOf N)) (fun l => F l.1)).symm
    simp only [tsum_fintype,he,sum_const,card_univ,←Nat.card_eq_fintype_card,rows_card h,
      nsmul_eq_mul,entry,Set.indicator_of_mem h]
  · let _ : IsEmpty (Row N A) := ⟨fun x => h (by
      have ht := batch_live x.val
      rwa [x.property] at ht)⟩
    simp [entry,h]

theorem batch_tensor {n : ℕ} (f : SchwartzMap ℝ ℂ)
    (hf : ∀ j, f (site a θ j) = (F j:ℂ))
    (hs : Summable (fun l : Fin (n+1) ↪ (grid ha θ N).Label =>
      cellTensor f n (fun i => (l i).1))) :
    HasSum (fun A : Batch (n+1) => entry F A.val N)
      (((grid ha θ N).factorialSum (cellTensor f n)).re / (n+1).factorial) := by
  let e := (Equiv.refl (Fin (n+1))).embeddingCongr (labelEquiv ha θ N)
  let g (x : Fin (n+1) ↪ GridLabels N) := cellTensor f n (fun i => site a θ (x i).1)
  have hsum : HasSum g ((grid ha θ N).factorialSum (cellTensor f n)) :=
    e.hasSum_iff.mpr hs.hasSum
  have he (x : Fin (n+1) ↪ GridLabels N) : Complex.reCLM (g x) = ∏ i, F (x i).1 := by
    simp [g, cellTensor_apply,hf,←Complex.ofReal_prod]
  have hr := Complex.reCLM.hasSum hsum
  simp only [he] at hr
  have ht := (hr.tsum_fiberwise batch).div_const ((n+1).factorial:ℝ)
  convert ht using 1 <;> try rfl
  ext A
  change _ = (∑' x : Row N A, ∏ i, F (x.val i).1) / _
  rw [order_sum,mul_div_cancel_left₀ _ (by positivity)]

end Mimics.Pattern

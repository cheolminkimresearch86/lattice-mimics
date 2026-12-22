module

public import Mimics.CancelSites

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {D I S W : Finset ℤ} {Y E : Multiset ℤ} {U : ℤ → ℝ} {j : ℤ}


scoped instance bagSpace : MeasurableSpace (Multiset ℤ) := ⊤
scoped instance bagSingleton : MeasurableSingletonClass (Multiset ℤ) :=
  ⟨fun _ => trivial⟩

def marked (k : ℕ) (U : ℤ → ℝ) (Y : Multiset ℤ) : ℝ :=
  if Y.card = k then (Y.map U).prod else 0

def bonus (S : Finset ℤ) (U : ℤ → ℝ) (Y : Multiset ℤ) :=
  marked S.card U Y / ∏ i ∈ S, U i

def loss (S : Finset ℤ) (U : ℤ → ℝ) (Y : Multiset ℤ) :=
  2 * (bonus S U Y * cost S Y)

def tilt (j : ℤ) (U : ℤ → ℝ) (y : ℤ) := U y * ((j:ℝ)-y)^2

theorem marked_nn (k : ℕ) (h : ∀ i, 0 ≤ U i) (Y : Multiset ℤ) :
    0 ≤ marked k U Y := by
  unfold marked
  split
  · exact Multiset.prod_nonneg (by
      intro x hx;obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hx;exact h j)
  · exact le_rfl

theorem bonus_nn (h : ∀ i, 0 ≤ U i) (S : Finset ℤ) (Y : Multiset ℤ) : 0 ≤ bonus S U Y :=
  div_nonneg (marked_nn _ h _) (prod_nonneg fun _ _ => h _)

theorem loss_nn (h : ∀ i, 0 ≤ U i) (S : Finset ℤ) (Y : Multiset ℤ) : 0 ≤ loss S U Y :=
  mul_nonneg (by norm_num) (mul_nonneg (bonus_nn h _ _) (cost_nn _ _))

theorem bonus_self (hp : ∀ i ∈ S, 0 < U i) : bonus S U S.val = 1 := by
  rw [bonus,marked,ite_eq_left (card_val _)]
  exact div_self (ne_of_gt (prod_pos hp))

theorem tilt_prod (j : ℤ) (U : ℤ → ℝ) (Y : Multiset ℤ) :
    (Y.map (tilt j U)).prod = (Y.map U).prod * (poly Y j)^2 := by
  unfold tilt poly
  rw [Multiset.prod_map_mul,Multiset.prod_map_pow]

theorem loss_eq (S : Finset ℤ) (U : ℤ → ℝ) (Y : Multiset ℤ) :
    loss S U Y = 2 * ∑ j ∈ S, marked S.card (tilt j U) Y /
      ((∏ i ∈ S, U i) * (denom S j)^2) := by
  rw [loss,cost,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold bonus res marked
  split
  · rw [tilt_prod,div_pow,mul_div_mul_comm]
  · simp

theorem pointwise (h : ∀ i, 0 ≤ U i) (hp : ∀ i ∈ S, 0 < U i) (Y : Multiset ℤ) :
    bonus S U Y - loss S U Y ≤ ({S.val} : Set (Multiset ℤ)).indicator 1 Y ∧
      ({S.val} : Set (Multiset ℤ)).indicator 1 Y ≤ bonus S U Y := by
  by_cases he : Y = S.val
  · subst Y; simp [loss,bonus_self hp,cost_self]
  rw [Set.indicator_of_notMem (show Y ∉ ({S.val} : Set _) from he)]
  refine ⟨?_,bonus_nn h _ _⟩
  by_cases hy : Y.card = S.card
  · unfold loss
    nlinarith [mul_le_mul_of_nonneg_left (wrong_cost hy he) (bonus_nn h S Y)]
  simp [loss,bonus,marked,hy]

end Mimics.Pattern

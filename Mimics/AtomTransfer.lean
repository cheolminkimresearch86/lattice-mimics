module

public import Mimics.PatternScore

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {D I S W : Finset ℤ} {Y E : Multiset ℤ} {U : ℤ → ℝ} {j : ℤ}

variable {P Q : Measure (Multiset ℤ)} {f g : Multiset ℤ → ℝ}

def Same (P Q : Measure (Multiset ℤ)) (f : Multiset ℤ → ℝ) : Prop :=
  Integrable f P ∧ Integrable f Q ∧ (∫ Y, f Y ∂P) = ∫ Y, f Y ∂Q

theorem Same.scale (hf : Same P Q f) (c : ℝ) :
    Same P Q (fun Y => c * f Y) := by
  exact ⟨hf.1.const_mul _,hf.2.1.const_mul _,by rw [integral_const_mul,integral_const_mul,hf.2.2]⟩

theorem Same.div (hf : Same P Q f) (c : ℝ) :
    Same P Q (fun Y => f Y / c) := by
  simpa only [div_eq_inv_mul] using hf.scale c⁻¹

theorem Same.addUp {α : Type*} {s : Finset α} {F : α → Multiset ℤ → ℝ}
    (hf : ∀ i ∈ s, Same P Q (F i)) : Same P Q (fun Y => ∑ i ∈ s, F i Y) := by
  have hp := fun i hi => (hf i hi).1
  have hq := fun i hi => (hf i hi).2.1
  refine ⟨integrable_finsetSum _ hp,integrable_finsetSum _ hq,?_⟩
  rw [integral_finsetSum _ hp,integral_finsetSum _ hq]
  exact sum_congr rfl fun i hi => (hf i hi).2.2

theorem same_loss (h : ∀ j ∈ S, Same P Q (marked S.card (tilt j U))) :
    Same P Q (loss S U) := by
  simp_rw [show loss S U = _ from funext (loss_eq S U)]
  exact (Same.addUp (s:=S) (F:=fun j Y => marked S.card (tilt j U) Y /
    ((∏ i ∈ S, U i) * denom S j ^ 2)) fun j hj => (h j hj).div _).scale 2

def errorMass (P : Measure (Multiset ℤ)) (S : Finset ℤ) (U : ℤ → ℝ) :=
  ∫ Y, loss S U Y ∂P

theorem atom [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hn : ∀ i, 0 ≤ U i) (hp : ∀ i ∈ S, 0 < U i)
    (h : Same P Q (marked S.card U))
    (ht : ∀ j ∈ S, Same P Q (marked S.card (tilt j U))) :
    P.real {S.val} - errorMass P S U ≤ Q.real {S.val} := by
  have hb : Same P Q (bonus S U) := h.div _
  have he := same_loss ht
  have hm := measurableSet_singleton S.val
  have hi (R : Measure (Multiset ℤ)) [IsProbabilityMeasure R] :
      Integrable (({S.val} : Set _).indicator (1 : Multiset ℤ → ℝ)) R :=
    (integrable_const (1:ℝ)).indicator hm
  have h1 := integral_mono (hi P) hb.1 (fun Y => (pointwise hn hp Y).2)
  have h2 := integral_mono (hb.2.1.sub he.2.1) (hi Q) (fun Y => (pointwise hn hp Y).1)
  rw [integral_indicator_one hm,hb.2.2] at h1
  simp only [Pi.sub_apply] at h2
  rw [integral_indicator_one hm,integral_sub hb.2.1 he.2.1,←he.2.2] at h2
  exact le_trans (sub_le_sub h1 le_rfl) h2

end Mimics.Pattern

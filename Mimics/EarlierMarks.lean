module

public import Mimics.RetainedFiber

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

def predict (χ : ℤ → ℝ) (S : Finset ℤ) (x : S → unitInterval) : Finset ℤ :=
  (univ.filter (fun i : S => (x i:ℝ) ≤ χ i.val)).image Subtype.val

theorem predict_meas (χ : ℤ → ℝ) (S : Finset ℤ) : Measurable (predict χ S) := by
  classical
  have ht (j : ℤ) : MeasurableSet {x | j ∈ predict χ S x} := by
    by_cases h : j ∈ S
    · have he : {x | j ∈ predict χ S x} =
          {x : S → unitInterval | (x ⟨j,h⟩:ℝ) ≤ χ j} := by
        ext x
        simp [predict,h]
      rw [he]
      exact measurableSet_le (measurable_subtype_coe.comp (measurable_pi_apply _)) measurable_const
    · have he : {x | j ∈ predict χ S x} = ∅ := Set.eq_empty_of_forall_notMem (by
        intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp (show j ∈ predict χ S x from hx)
        exact h i.property)
      rw [he];exact MeasurableSet.empty
  have hp (T : Finset ℤ) : MeasurableSet {x | predict χ S x = T} := by
    simp only [Finset.ext_iff,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases h : j ∈ T
    · simpa only [h,iff_true] using (ht j)
    · simp only [h,iff_false];exact (ht j).compl
  intro E _
  rw [show predict χ S ⁻¹' E = ⋃ T ∈ E, {x | predict χ S x = T} by ext;simp]
  exact MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun _ => hp T

theorem earlier (hv : Expanding v) (hm : m ≤ n) {w : LabSpace}
    (h : keep (v n) w = (D : Set Slot)) (hs : bag D = S.val) {e : S → Slot}
    (d : Labelling D S e) :
    output (v m) w = (predict (v m) S (draw e w.2)).val := by
  have hu : keep (v m) w ⊆ (D:Set Slot) := by
    rw [←h]
    exact fun l hl => ⟨hl.1,hl.2.trans (hv.mono _ hm)⟩
  have ht := cut_eq _ (D.finite_toSet.subset hu)
  have hd : cut (v m) w ⊆ D := coe_subset.mp (ht.symm ▸ hu)
  have hn : (output (v m) w).Nodup := by
    have hb : (bag D).Nodup := hs.symm ▸ S.nodup
    exact Multiset.nodup_of_le (Multiset.map_le_map (val_le_iff.mpr hd)) hb
  apply (Multiset.Nodup.ext hn (Finset.nodup _)).mpr
  intro j
  change j ∈ bag (cut _ w) ↔ j ∈ predict _ _ _
  rw [bag,Multiset.mem_map,predict,mem_image]
  constructor
  · rintro ⟨l,hl,rfl⟩
    obtain ⟨i,rfl⟩ := (d.covers _).mp (hd hl)
    have hh : e i ∈ keep (v m) w := ht ▸ (show e i ∈ (cut (v m) w : Set Slot) from hl)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [←d.site];exact hh.2⟩,(d.site i).symm⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨e i,?_,d.site i⟩
    change e i ∈ (cut (v m) w : Set Slot)
    rw [ht]
    have hx : e i ∈ keep (v n) w := h.symm ▸ (show e i ∈ (D:Set Slot) from d.mem i)
    exact ⟨hx.1,by rw [d.site];exact (mem_filter.mp hi).2⟩

def noEarlier (v : ℕ → ℤ → ℝ) (A : ℕ → Finset (Finset ℤ)) (N n : ℕ) : Set LabSpace :=
  {w | ∀ m ∈ Ico N n, output (v m) w ∉ patterns (A m)}

def decision (v : ℕ → ℤ → ℝ) (A : ℕ → Finset (Finset ℤ)) (N n : ℕ) (S : Finset ℤ) :=
  {x : S → unitInterval | ∀ m ∈ Ico N n, predict (v m) S x ∉ A m}

def weight (v : ℕ → ℤ → ℝ) (A : ℕ → Finset (Finset ℤ)) (N n : ℕ) (S : Finset ℤ) :=
  conditional (v n) S (decision v A N n S)

theorem weight_bounds (hv : Expanding v) (A : ℕ → Finset (Finset ℤ)) (N n : ℕ) (S : Finset ℤ) :
    weight v A N n S ∈ Set.Icc (0:ℝ) 1 := conditional_bounds (hv.prob n) _ _

theorem noEarlier_meas : MeasurableSet (noEarlier v A N n) := by
  simp only [noEarlier,Set.ofPred_forall]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    ((Set.to_countable (patterns (A m))).measurableSet.preimage (output_meas (v m))).compl

theorem decision_meas : MeasurableSet (decision v A N n S) := by
  simp only [decision,Set.ofPred_forall]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    ((Set.to_countable (A m : Set (Finset ℤ))).measurableSet.preimage (predict_meas (v m) S)).compl

theorem decides (hv : Expanding v) {e : S → Slot} (d : Labelling D S e)
    (hs : bag D = S.val) {w : LabSpace} (h : keep (v n) w = (D:Set Slot)) :
    w ∈ noEarlier v A N n ↔ draw e w.2 ∈ decision v A N n S := by
  apply forall_congr'
  intro m
  apply forall_congr'
  intro hm
  rw [earlier hv (mem_Ico.mp hm).2.le h hs d,mem_patterns]
  exact not_congr ⟨fun ⟨T,hT,ht⟩ => (eq_of_veq ht).symm ▸ hT,fun ht => ⟨_,ht,rfl⟩⟩

end Mimics.Endpoint

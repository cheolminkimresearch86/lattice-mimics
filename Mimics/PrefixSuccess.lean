module

public import Mimics.PrefixRead

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {N k n r : ℕ} {I S W : Finset ℤ}

open Parity Scalar
variable {M R m : ℕ} {X : Counts} {u b : ℝ}

open scoped Classical in
def typical (P : Measure Counts) (N R : ℕ) (E : ℝ) :=
  (win N).powerset.filter fun S =>
    Regular (2*R) (mult (strip R (2*R) S)) (1-rho P) E

theorem typical_iff {E : ℝ} :
    S ∈ typical P N R E ↔ S ⊆ win N ∧
      Regular (2*R) (mult (strip R (2*R) S)) (1-rho P) E := by simp [typical]

theorem core_event {w : LabSpace} (K : Mask a B) (n k : ℕ) (hc : ∀ j, w.1 j ≤ 1)
    (hf : (keep (K.profile (n+k)) w).Finite) (hx : w ∉ faulty K n k) :
    ∃ S ⊆ win (n+k+k), output (K.profile (n+k)) w = S.val ∧ Core w.1 n S := by
  let χ := K.profile (n+k)
  have hl : w.1 ∈ live (cut χ w) := by
    intro l h
    change l ∈ (cut χ w : Set Slot) at h
    rw [cut_eq χ hf] at h
    exact h.1
  let S := (cut χ w).image Prod.fst
  have he (i) (hi : i ∈ S) : w.1 i = 1 ∧ w ∈ trial χ i := by
    obtain ⟨⟨i,j⟩,hj,rfl⟩ := mem_image.mp hi
    have h1 : j < w.1 i := hl _ hj
    have h2 := hc i
    have hz : j = 0 := by omega
    subst j
    change (i,0) ∈ (cut χ w : Set Slot) at hj
    rw [cut_eq _ hf] at hj
    exact ⟨show w.1 i = 1 by omega,trial_iff.mpr hj.2⟩
  refine ⟨S,?_,(image_val_of_injOn (live_inj hc hl)).symm,fun i hi => (he i hi).1,?_⟩
  · intro i hi
    by_contra h
    apply hx
    right
    exact Set.mem_iUnion.mpr ⟨i,by rw [ite_eq_right h];exact (he i hi).2⟩
  · intro i hi hv
    have h : w ∈ trial χ i := by
      by_contra hh
      exact hx (.inl (Set.mem_iUnion₂.mpr ⟨i,hi,hh⟩))
    apply mem_image.mpr
    refine ⟨(i,0),?_,rfl⟩
    change (i,0) ∈ (cut χ w : Set Slot)
    rw [cut_eq χ hf]
    exact ⟨show 0 < w.1 i by omega,trial_iff.mp h⟩

theorem failure_bound (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P)
    (K : Mask a B) (hμ : Fair μ) (hn : n ≤ R) (hu : 0 < u) {E : ℝ}
    (hE : u+2+4*((R:ℝ)-n) ≤ E) (hk : 0 < k) :
    (retained P μ (K.profile (n+k))).real
      (patterns (typical P (n+k+k) R E))ᶜ ≤
    (2*(n:ℝ)+1 + (2*((n:ℝ)+k)+1)) * (K.price / k^6) +
      (2*R:ℕ) * (2 * Real.exp (-(u^2)/(8*((2*R:ℕ):ℝ)))) := by
  let _ := hp.1
  have hme : BoundedMeans P := by
    exact ⟨1,by simp,fun j => by
      apply le_trans (lintegral_mono_ae (hp.2.1.mono fun N hN => show (N j:ℝ≥0∞) ≤ 1 by
        exact_mod_cast hN j))
      simp⟩
  let D := noise P R (2*R) u
  let A := typical P (n+k+k) R E
  have ht : (ensemble P μ).real (Prod.fst ⁻¹' D) = P.real D := by
    rw [←map_measureReal_apply measurable_fst (show MeasurableSet D from noise_meas ..),
      ensemble,Measure.map_fst_prod,measure_univ,one_smul]
  rw [retained,map_measureReal_apply (output_meas _) (Set.to_countable _).measurableSet]
  refine le_trans (b:=(ensemble P μ).real (faulty K n k ∪ Prod.fst ⁻¹' D)) ?_ ?_
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [show ∀ᵐ w ∂ensemble P μ, ∀ j, w.1 j ≤ 1 from
      Measure.quasiMeasurePreserving_fst.ae hp.2.1,finite_keep hme hμ ((K.valid ha.1).prob (n+k))]
      with w hw hf h
    by_contra hx
    obtain ⟨S,hs,he,hc⟩ := core_event K n k hw hf (fun r => hx (.inl r))
    have h1 := prefix_regular hc hn hu (P:=P) (fun r => hx (.inr r))
    exact h (mem_patterns.mpr ⟨S,typical_iff.mpr
      ⟨hs,fun j hj => (h1 j hj).trans hE⟩,he⟩)
  · exact (measureReal_union_le _ _).trans (add_le_add (faulty_bound ha.1 K hμ n hk)
      (ht.trans_le (noise_bound ha hp R (2*R) hu)))

end Mimics.Pattern

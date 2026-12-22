module

public import Mimics.CutSlices
public import Mimics.Proposition91

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Set
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000
variable {a B v : ℝ} {J : Measure Joint} {P Q : Measure Counts} {c : Coeff}
variable {D : Set Counts}

theorem count_split (hv : v ∈ Ioo (0:ℝ) 1) (hj : JointLaw J) (hd : MeasurableSet D) :
    J.map Prod.snd D = J (Ico 0 v ×ˢ D) + J (Ico v 1 ×ˢ D) := by
  rw [Measure.map_apply measurable_snd hd,←measure_union _ (measurableSet_Ico.prod hd)]
  · apply measure_congr
    filter_upwards [hj.2] with p hp
    simp only [mem_preimage,mem_union,mem_prod]
    rw [←or_and_right,←mem_union,Ico_union_Ico_eq_Ico hv.1.le hv.2.le,and_iff_right hp]
  · exact Set.disjoint_left.mpr fun _ h g => (not_le.mpr h.1.2) g.1.1

theorem recut_count (hj : JointLaw J) (hd : MeasurableSet D) (v : ℝ) :
    (J.map (recut v)).map Prod.snd (back D) =
      J (Ico 0 v ×ˢ D) + J (Ico v 1 ×ˢ back D) := by
  have h : (Prod.snd : Joint → Counts) ⁻¹' back D = (univ : Set ℝ) ×ˢ back D := by
    ext p; simp
  have hs : shift 1 ⁻¹' back D = D := by
    ext N
    change shift (-1) (shift 1 N) ∈ D ↔ _
    rw [show shift (-1) (shift 1 N) = N by funext i; simp [shift]]
  rw [Measure.map_apply measurable_snd (back_meas hd),h,recut_rect v hj MeasurableSet.univ
    (back_meas hd),hs,bottom,topPart,preimage_univ,preimage_univ,inter_univ,inter_univ]

theorem changed_marginal (ha : a ∈ Ioo (0:ℝ) 1) (hp : Sampled a P)
    (hc : balanced P c) (hn : ∃ S, c S ≠ 0) :
    (tilt c P).map Prod.snd ≠ P ∨
      ∃ v ∈ Ioo (0:ℝ) 1, ((tilt c P).map (recut v)).map Prod.snd ≠ P := by
  let _ := hp.1
  have hj := tilt_joint hp hc
  let _ := hj.1
  obtain ⟨D,hd,_,he⟩ := unequal_slices ha hp hc hn
  by_cases h : (tilt c P).map Prod.snd = P
  · right
    by_contra! hu
    apply he
    apply slice_identified hd (back_meas hd)
    intro v hv
    apply (ENNReal.add_left_inj (measure_ne_top (tilt c P) (Ico v 1 ×ˢ back D))).mp
    rw [←recut_count hj hd v,←count_split hv hj (back_meas hd),hu v hv,h]
  · exact Or.inl h

/-- A single witness has all the calibrations, a different count marginal,
genuine phase dependence and failure of invariance under a full step. -/
theorem proposition_9_1_strong (ha : 0 < a) (hb : 0 < B) (hw : a*(1+B) ≤ 1) :
    ∃ (P : Measure Counts) (J : Measure Joint),
      Sampled a P ∧ calibrated ha B (uniform.prod P) ∧ calibrated ha B J ∧
      physical ha J ≠ physical ha (uniform.prod P) ∧
      (physical ha J).map (move a) ≠ physical ha J ∧
      (∀ Q : Measure Counts, IsProbabilityMeasure Q → J ≠ uniform.prod Q) ∧
      J.map Prod.snd ≠ P := by
  have hu : a < 1 := by nlinarith
  obtain ⟨P,hp,_⟩ := reference a ⟨ha,hu⟩
  let _ := hp.1
  let _ := Alignment.uniform_phase.1
  obtain ⟨c,hc,hn⟩ := annihilator ha hp
  have hj := tilt_joint hp hc
  have hf := uniform_marginal hp hc
  have hs := tilted_simple hp c
  have ht := tilted_sites hp hc
  have hm := tilted_mimic ha hb hw hp hc
  have hstep := not_step_invariant ha hu hp hc hn
  have h0 := calibration ha ⟨inferInstance,product_phase P⟩
    (by rw [Measure.map_fst_prod,measure_univ,one_smul]) (original_simple hp)
    (original_sites hp) (original_mimic ha hb hw hp)
  have distinct (J : Measure Joint) (h : (physical ha J).map (move a) ≠ physical ha J) :
      physical ha J ≠ physical ha (uniform.prod P) := by
    intro he
    apply h
    rw [he]
    simpa only [Measure.map_id] using!
      Quad.field_invariant ha (Binary.reference_stationary hp) a
  rcases changed_marginal ⟨ha,hu⟩ hp hc hn with h | ⟨v,hv,h⟩
  · exact ⟨P,tilt c P,hp,h0,calibration ha hj hf hs ht hm,distinct _ hstep,hstep,
      fun Q hq => dependent ⟨ha,hu⟩ hp hc hn Q,h⟩
  · have hm' := mimic_move hm (-a*v)
    have hstep' := step_after_move hstep (-a*v)
    rw [←recut_physical] at hm' hstep'
    exact ⟨P,_,hp,h0,calibration ha (recut_law hv hj) (recut_uniform hv hj hf)
      (recut_simple hs v) (recut_sites hv hj ht) hm',distinct _ hstep',hstep',
      fun Q hq => recut_dependent ⟨ha,hu⟩ hp hc hn hv Q,h⟩

end Mimics.Coupling

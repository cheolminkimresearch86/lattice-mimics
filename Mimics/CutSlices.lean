module

public import Mimics.PhaseCut

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Set
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000
variable {a v : ℝ} {J : Measure Joint} {P Q : Measure Counts} {c : Coeff}
variable {I : Set ℝ} {D : Set Counts}

theorem fst_rect (hu : J.map Prod.fst = uniform) (hi : MeasurableSet I) :
    J (I ×ˢ (univ : Set Counts)) = uniform I := by
  rw [←hu,Measure.map_apply measurable_fst hi]
  congr 1
  ext p
  simp

theorem pre_product [IsProbabilityMeasure Q] (hj : JointLaw J)
    (hu : J.map Prod.fst = uniform) (hq : J.map (recut v) = uniform.prod Q)
    {W : Set ℝ} {E : Set Counts} (hi : MeasurableSet I) (hw : MeasurableSet W)
    (he : MeasurableSet E) (hp : ∀ p : Joint, p.1 ∈ Ico (0:ℝ) 1 →
      ((recut v p).1 ∈ W ↔ p.1 ∈ I))
    (hd : ∀ p : Joint, p.1 ∈ I → ((recut v p).2 ∈ E ↔ p.2 ∈ D)) :
    J (I ×ˢ D) = uniform I * Q E := by
  have h1 : J (I ×ˢ D) = uniform W * Q E := by
    rw [←Measure.prod_prod,←hq,Measure.map_apply (recut_meas v) (hw.prod he)]
    apply measure_congr
    filter_upwards [hj.2] with p hp'
    simp only [mem_prod,mem_preimage,hp p hp']
    by_cases h : p.1 ∈ I
    · rw [hd p h]
    · simp [h]
  have h2 : uniform I = uniform W := by
    rw [←fst_rect hu hi,←mul_one (uniform W),←measure_univ (μ:=Q),←Measure.prod_prod,←hq,
      Measure.map_apply (recut_meas v) (hw.prod MeasurableSet.univ)]
    apply measure_congr
    filter_upwards [hj.2] with p hp'
    simp only [mem_prod,mem_preimage,hp p hp',mem_univ]
  rw [h1,h2]

theorem prefix_product [IsProbabilityMeasure Q] (hj : JointLaw J)
    (hu : J.map Prod.fst = uniform) (hq : J.map (recut v) = uniform.prod Q)
    (hd : MeasurableSet D) (hi : MeasurableSet I) (hs : I ⊆ Ico 0 v) :
    J (I ×ˢ D) = uniform I * Q (back D) := by
  let W := {y : ℝ | 1-v ≤ y ∧ y-(1-v) ∈ I}
  have hw : MeasurableSet W := measurableSet_Ici.inter (hi.preimage (measurable_id.sub_const _))
  apply pre_product hj hu hq hi hw (back_meas hd)
  · intro p hp
    simp only [W,mem_ofPred,recut]
    split
    · rw [add_sub_cancel_right,and_iff_right (by linarith [hp.1])]
    · rename_i h
      exact iff_of_false (fun h1 => by linarith [h1.1,hp.2]) (fun h1 => h (hs h1).2)
  · intro p hp
    rw [recut,ite_eq_left (hs hp).2]
    change shift (-1) (shift 1 p.2) ∈ D ↔ _
    rw [show shift (-1) (shift 1 p.2) = p.2 by funext i; simp [shift]]

theorem suffix_product [IsProbabilityMeasure Q] (hj : JointLaw J)
    (hu : J.map Prod.fst = uniform) (hq : J.map (recut v) = uniform.prod Q)
    (hd : MeasurableSet D) (hi : MeasurableSet I) (hs : I ⊆ Ico v 1) :
    J (I ×ˢ D) = uniform I * Q D := by
  let W := {y : ℝ | y < 1-v ∧ y-(-v) ∈ I}
  have hw : MeasurableSet W := measurableSet_Iio.inter (hi.preimage (measurable_id.sub_const _))
  apply pre_product hj hu hq hi hw hd
  · intro p hp
    simp only [W,mem_ofPred,recut]
    split
    · rename_i h
      exact iff_of_false (fun h1 => by linarith [h1.1,hp.1]) (fun h1 => (not_le.mpr h) (hs h1).1)
    · rw [add_sub_cancel_right,and_iff_right (by linarith [hp.2])]
  · intro p hp
    rw [recut,ite_eq_right (not_lt.mpr (hs hp).1)]

/-- A continuous event probability is determined even at the ends of an open slab. -/
theorem constant_strip [IsProbabilityMeasure P] {s t : ℝ} {q : ℝ≥0∞}
    (hd : MeasurableSet D) (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t)
    (h : ∀ I : Set ℝ, MeasurableSet I → I ⊆ Ico s t →
      tilt c P (I ×ˢ D) = uniform I * q) :
    Set.EqOn (slice c P D) (fun _ => q.toReal) (Icc s t) := by
  have hc := (closed_slice P c D).mono (Icc_subset_Icc hs ht)
  have hi : Integrable (slice c P D) (volume.restrict (Ico s t)) := by
    rw [restrict_Ico_eq_restrict_Icc]
    exact hc.integrableOn_Icc
  have he : slice c P D =ᵐ[volume.restrict (Ico s t)] fun _ => q.toReal := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi (integrable_const _)
    intro I hI _
    have hm := hI.inter (measurableSet_Ico (a:=s) (b:=t))
    have sub : I ∩ Ico s t ⊆ Ico (0:ℝ) 1 := inter_subset_right.trans (Ico_subset_Ico hs ht)
    have hx := rect_real c P hm hd
    rw [Measure.real,h _ hm inter_subset_right,ENNReal.toReal_mul,uniform,Measure.restrict_apply hm,
      Measure.restrict_restrict hm,inter_eq_left.mpr sub] at hx
    rw [setIntegral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply hI,
      Measure.restrict_restrict hI]
    exact hx.symm
  rw [restrict_Ico_eq_restrict_Icc] at he
  apply Measure.eqOn_of_ae_eq he hc continuousOn_const
  rw [interior_Icc,closure_Ioo hst.ne]

theorem recut_dependent (ha : a ∈ Ioo (0:ℝ) 1) (hp : Sampled a P)
    (hc : balanced P c) (hn : ∃ S, c S ≠ 0) (hv : v ∈ Ioo (0:ℝ) 1)
    (Q : Measure Counts) [IsProbabilityMeasure Q] :
    (tilt c P).map (recut v) ≠ uniform.prod Q := by
  let _ := hp.1
  obtain ⟨D,hd,_,he⟩ := unequal_slices ha hp hc hn
  intro h
  have hj := tilt_joint hp hc
  have hu := uniform_marginal hp hc
  have h1 := constant_strip (back_meas hd) le_rfl hv.2.le hv.1
    (fun _ => prefix_product hj hu h (back_meas hd))
  have h2 := constant_strip (back_meas hd) hv.1.le le_rfl hv.2
    (fun _ => suffix_product hj hu h (back_meas hd))
  apply he
  exact (shifted_slice hp c hd).symm.trans
    ((h2 (right_mem_Icc.mpr hv.2.le)).trans ((h2 (left_mem_Icc.mpr hv.2.le)).symm.trans
      ((h1 (right_mem_Icc.mpr hv.1.le)).trans (h1 (left_mem_Icc.mpr hv.1.le)).symm)))

end Mimics.Coupling

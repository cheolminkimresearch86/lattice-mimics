module

public import Mimics.TiltSites
public import Mimics.TiltDependent

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Set
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000
variable {a B v : ℝ} {J : Measure Joint} {P Q : Measure Counts} {c : Coeff}
variable {I : Set ℝ} {D : Set Counts}

/-- Re-express a physical translation by -av in the original fundamental cell. -/
def recut (v : ℝ) (p : Joint) : Joint :=
  if p.1 < v then (p.1 + (1-v),shift 1 p.2) else (p.1 + (-v),p.2)

theorem recut_meas (v : ℝ) : Measurable (recut v) := by
  have hs : Measurable (shift 1) := (translateIndices _).measurable
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    ((measurable_fst.add_const _).prodMk (hs.comp measurable_snd))
    ((measurable_fst.add_const _).prodMk measurable_snd)

theorem recut_law (hv : v ∈ Ioo (0:ℝ) 1) (hj : JointLaw J) :
    JointLaw (J.map (recut v)) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff (recut_meas v).aemeasurable).mpr hj.1,
    (ae_map_iff (recut_meas v).aemeasurable (measurable_fst measurableSet_Ico)).mpr ?_⟩
  filter_upwards [hj.2] with p hp
  rcases hp with ⟨hl,hr⟩
  rcases hv with ⟨hv,hu⟩
  unfold recut
  split <;> simp only [mem_Ico] <;> constructor <;> linarith

theorem recut_simple (hs : simple J) (v : ℝ) : simple (J.map (recut v)) := by
  unfold simple
  apply (ae_map_iff (recut_meas v).aemeasurable (by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le ((measurable_pi_apply j).comp measurable_snd) measurable_const)).mpr
  filter_upwards [hs] with p hp
  intro j
  unfold recut
  split
  · exact hp (j+1)
  · exact hp j

theorem recut_physical (ha : 0 < a) (J : Measure Joint) (v : ℝ) :
    physical ha (J.map (recut v)) = (physical ha J).map (move (-a*v)) := by
  rw [physical,physical,Measure.map_map (grid_measurable ha) (recut_meas v),
      Measure.map_map (move _).measurable (grid_measurable ha)]
  apply congrArg (fun f : Joint → Config => J.map f)
  funext p
  simp only [Function.comp_apply,recut]
  split
  · rw [grid_shift]
    change (grid ha _ p.2).translate _ = (grid ha p.1 p.2).translate _
    rw [translate_grid,translate_grid,Int.cast_one]
    congr 1
    field_simp
    ring
  · change grid ha (p.1 + -v) p.2 = (grid ha p.1 p.2).translate _
    rw [translate_grid]
    congr 1
    field_simp

theorem move_commute (s t : ℝ) : (move s) ∘ (move t) = (move t) ∘ (move s) := by
  funext X
  apply Config.countingMeasure_injective
  ext E he
  change ((X.translate t).translate s).countingMeasure E =
    ((X.translate s).translate t).countingMeasure E
  simp only [Config.countingMeasure_apply _ he,Config.count_translate,preimage_preimage]
  simp only [add_right_comm _ s t]

theorem step_after_move {X : Measure Config} (h : X.map (move a) ≠ X) (t : ℝ) :
    (X.map (move t)).map (move a) ≠ X.map (move t) := by
  intro he
  rw [Measure.map_map (move _).measurable (move _).measurable,move_commute,
    ←Measure.map_map (move t).measurable (move a).measurable] at he
  exact h ((move t).measurableEmbedding.map_injective he)

def bottom (v : ℝ) (I : Set ℝ) := Ico 0 v ∩ (fun x : ℝ => x+(1-v)) ⁻¹' I
def topPart (v : ℝ) (I : Set ℝ) := Ico v 1 ∩ (fun x : ℝ => x+(-v)) ⁻¹' I

theorem bottom_meas (v : ℝ) (hi : MeasurableSet I) : MeasurableSet (bottom v I) :=
  measurableSet_Ico.inter (hi.preimage (measurable_id.add_const _))
theorem top_meas (v : ℝ) (hi : MeasurableSet I) : MeasurableSet (topPart v I) :=
  measurableSet_Ico.inter (hi.preimage (measurable_id.add_const _))

theorem recut_rect (v : ℝ) (hj : JointLaw J)
    (hi : MeasurableSet I) (hd : MeasurableSet D) :
    J.map (recut v) (I ×ˢ D) =
      J (bottom v I ×ˢ (shift 1 ⁻¹' D)) + J (topPart v I ×ˢ D) := by
  rw [Measure.map_apply (recut_meas v) (hi.prod hd),←measure_union _ ((top_meas v hi).prod hd)]
  · apply measure_congr
    filter_upwards [hj.2] with p hp
    simp only [mem_preimage,mem_prod,mem_union,bottom,topPart,mem_inter_iff,mem_Ico,recut]
    split
    · rename_i h; simp [h,hp.1,not_le.mpr h]
    · rename_i h; simp [h,hp.2,le_of_not_gt h]
  · apply Set.disjoint_left.mpr
    intro p hp hq
    exact (not_le.mpr hp.1.1.2) hq.1.1.1

theorem recut_volume (hv : v ∈ Ioo (0:ℝ) 1) (hi : MeasurableSet I) :
    uniform (bottom v I) + uniform (topPart v I) = uniform I := by
  have hl : bottom v I = (fun x : ℝ => x+(1-v)) ⁻¹' (I ∩ Ico (1-v) 1) := by
    ext x
    simp only [bottom,mem_inter_iff,mem_preimage,mem_Ico]
    constructor
    · rintro ⟨⟨a,b⟩,h⟩;exact ⟨h,by linarith,by linarith⟩
    · rintro ⟨h,a,b⟩;exact ⟨⟨by linarith,by linarith⟩,h⟩
  have hu : topPart v I = (fun x : ℝ => x+(-v)) ⁻¹' (I ∩ Ico 0 (1-v)) := by
    ext x
    simp only [topPart,mem_inter_iff,mem_preimage,mem_Ico]
    constructor
    · rintro ⟨⟨a,b⟩,h⟩;exact ⟨h,by linarith,by linarith⟩
    · rintro ⟨h,a,b⟩;exact ⟨⟨by linarith,by linarith⟩,h⟩
  rw [uniform,Measure.restrict_apply (bottom_meas v hi),Measure.restrict_apply (top_meas v hi),
    Measure.restrict_apply hi,inter_eq_left.mpr (show bottom v I ⊆ Ico 0 1 from
      fun _ h => ⟨h.1.1,h.1.2.trans hv.2⟩),inter_eq_left.mpr (show topPart v I ⊆ Ico 0 1 from
      fun _ h => ⟨hv.1.le.trans h.1.1,h.1.2⟩),hl,hu,measure_preimage_add_right,measure_preimage_add_right,
    ←measure_union _ (hi.inter measurableSet_Ico)]
  · rw [←inter_union_distrib_left,union_comm,Ico_union_Ico_eq_Ico (by linarith [hv.2]) (by linarith [hv.1])]
  · exact Set.disjoint_left.mpr fun _ h g => (not_le.mpr g.2.2) h.2.1

theorem recut_uniform (hv : v ∈ Ioo (0:ℝ) 1) (hj : JointLaw J)
    (hu : J.map Prod.fst = uniform) : (J.map (recut v)).map Prod.fst = uniform := by
  have hf (L : Measure Joint) (s : Set ℝ) (hs : MeasurableSet s) :
      L.map Prod.fst s = L (s ×ˢ (univ : Set Counts)) := by
    rw [Measure.map_apply measurable_fst hs]
    congr 1
    ext p
    simp
  apply Measure.ext
  intro I hi
  rw [hf _ I hi,recut_rect v hj hi MeasurableSet.univ,preimage_univ,
     ←hf J _ (bottom_meas v hi),←hf J _ (top_meas v hi),hu,recut_volume hv hi]

theorem recut_sites (hv : v ∈ Ioo (0:ℝ) 1) (hj : JointLaw J) (hs : sites a J) :
    sites a (J.map (recut v)) := by
  intro j I hi
  have he : shift 1 ⁻¹' (Binary.occupied {j}) = Binary.occupied {j+1} := by
    ext N; simp [Binary.occupied,shift]
  rw [recut_rect v hj hi (Binary.occupied_meas _),he,
      hs _ _ (bottom_meas v hi),hs _ _ (top_meas v hi),←add_mul,recut_volume hv hi]

end Mimics.Coupling

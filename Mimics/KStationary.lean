module

public import Mimics.KGenerate
public import Mimics.KDistributions

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

open MeasurableSpace
abbrev Windows := Finset (ℝ × ℝ)
def record (I : Windows) : Config → (I → ℝ) :=
  readout (fun i : I => i.val.1) (fun i : I => i.val.2)

def family : Set (Set Config) :=
  {S | ∃ (I : Windows) (E : Set (I → ℝ)), MeasurableSet E ∧ S = record I ⁻¹' E}

theorem family_inter : IsPiSystem family := by
  rintro _ ⟨I,E,hE,rfl⟩ _ ⟨J,F,hF,rfl⟩ _
  let R (U V : Windows) (h : U ⊆ V) (x : V → ℝ) (i : U) := x ⟨i.val,h i.property⟩
  have hr (U V : Windows) (h : U ⊆ V) : Measurable (R U V h) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  exact ⟨I ∪ J,_,(hr I (I ∪ J) subset_union_left hE).inter
    (hr J (I ∪ J) subset_union_right hF),rfl⟩

theorem family_generates : (inferInstance : MeasurableSpace Config) = generateFrom family := by
  refine le_antisymm ?_ (generateFrom_le ?_)
  · suffices @Measurable Config Config (generateFrom family) _ id from fun _ hs => this hs
    apply @config_meas Config (generateFrom family) id
    intro s t E hE
    let I : Windows := {(s,t)}
    let i : I := ⟨(s,t),by simp [I]⟩
    exact measurableSet_generateFrom ⟨I,_,measurable_pi_apply i hE,rfl⟩
  · rintro _ ⟨I,E,hE,rfl⟩
    exact (show Measurable (record I) from readout_meas _ _) hE

theorem proposition_9_2 {X : Measure Config} (h : KLaw X) : Invariant X := by
  let _ := h.1
  intro w
  change X.map (move w) = X.map id
  rw [Measure.map_id]
  let _ := (moved_K h w).1
  refine ext_of_generate_finite _ family_generates family_inter ?_ (by simp)
  rintro _ ⟨I,E,hE,rfl⟩
  have hm : Measurable (record I) := readout_meas _ _
  rw [←Measure.map_apply hm hE,←Measure.map_apply hm hE]
  exact congrArg (fun m : Measure (I → ℝ) => m E)
    (joint_windows (fun i : I => i.val.1) (fun i : I => i.val.2) h w)

end Mimics.HalfTest

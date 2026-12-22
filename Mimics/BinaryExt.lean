module

public import Mimics.BinaryLimit

@[expose] public section
/-! The inclusion cylinders generate the binary sigma algebra. This is the
measure uniqueness form of inclusion-exclusion. Transfer to the original
unbounded count space only uses the binary support of the reference law. -/
noncomputable section
open MeasureTheory Set MeasurableSpace
namespace Mimics.Binary

theorem hit_union (I J : Finset ℤ) : hit (I ∪ J) = hit I ∩ hit J := by
  ext x
  simp only [hit, mem_ofPred_eq, Finset.mem_union, mem_inter_iff]
  exact ⟨fun h => ⟨fun j hj => h j (.inl hj), fun j hj => h j (.inr hj)⟩,
    fun ⟨h,k⟩ j hj => hj.elim (h j) (k j)⟩

theorem hit_pi : IsPiSystem (Set.range hit) := by
  rintro _ ⟨I,rfl⟩ _ ⟨J,rfl⟩ _
  exact ⟨_, hit_union I J⟩

theorem hit_generate : (inferInstance : MeasurableSpace Ω) = generateFrom (Set.range hit) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    apply measurable_iff_comap_le.mp
    apply measurable_to_bool
    have he : (fun x : Ω => x i) ⁻¹' {true} = hit {i} := by ext x; simp [hit]
    rw [he]
    exact measurableSet_generateFrom ⟨_, rfl⟩
  · apply generateFrom_le
    rintro _ ⟨I,rfl⟩
    exact (hit_clopen I).1.measurableSet

theorem hit_ext {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ I, P.real (hit I) = Q.real (hit I)) : P = Q := by
  refine ext_of_generate_finite _ hit_generate hit_pi ?_ (by simp)
  rintro _ ⟨I,rfl⟩
  exact (measureReal_eq_measureReal_iff).mp (h I)

theorem binary_unique {a : ℝ} {P Q : Measure Ω} (h : DPP a P) (g : DPP a Q) : P = Q := by
  let _ := h.1
  let _ := g.1
  exact hit_ext fun I => (h.2 I).trans (g.2 I).symm

def encode (x : Ω) : Counts := fun j => if x j then 1 else 0
def decode (N : Counts) : Ω := fun j => decide (N j = 1)
def occupied (I : Finset ℤ) : Set Counts := {N | ∀ j ∈ I, N j = 1}

theorem encode_meas : Measurable encode := by
  apply Measurable.of_eval
  intro i
  exact (measurable_of_countable (fun b : Bool => if b then (1:ℕ) else 0)).comp
    (measurable_pi_apply i)

theorem decode_meas : Measurable decode := by
  apply Measurable.of_eval
  intro i
  exact (measurable_of_countable (fun n : ℕ => decide (n = 1))).comp (measurable_pi_apply i)

theorem decode_hit (I : Finset ℤ) : decode ⁻¹' hit I = occupied I := by
  ext x
  simp [decode, hit, occupied]

theorem occupied_meas (I : Finset ℤ) : MeasurableSet (occupied I) :=
  decode_hit I ▸ decode_meas (hit_clopen I).1.measurableSet

theorem encode_occupied (I : Finset ℤ) : encode ⁻¹' occupied I = hit I := by
  ext x
  simp [encode, occupied, hit]

theorem decodes {a : ℝ} {P : Measure Counts} (h : Sampled a P) : DPP a (P.map decode) := by
  let _ := h.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff decode_meas.aemeasurable).mpr h.1, fun I => ?_⟩
  rw [map_measureReal_apply decode_meas (hit_clopen I).1.measurableSet, decode_hit]
  exact h.2.2 I

theorem encodes {a : ℝ} {P : Measure Ω} (h : DPP a P) : Sampled a (P.map encode) := by
  let _ := h.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff encode_meas.aemeasurable).mpr h.1, ?_, fun I => ?_⟩
  · apply ae_map_iff encode_meas.aemeasurable (by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j =>
        measurableSet_le (measurable_pi_apply j) measurable_const) |>.mpr
    exact Filter.Eventually.of_forall fun x j => by unfold encode; split <;> simp
  · change (P.map encode).real (occupied I) = _
    rw [map_measureReal_apply encode_meas (occupied_meas I), encode_occupied]
    exact h.2 I

theorem roundtrip {a : ℝ} {P : Measure Counts} (h : Sampled a P) :
    (P.map decode).map encode = P := by
  rw [Measure.map_map encode_meas decode_meas]
  refine Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
  filter_upwards [h.2.1] with N hn
  funext j
  have hj := hn j
  simp [encode, decode]
  split <;> omega


theorem sampled_unique {a : ℝ} {P Q : Measure Counts} (h : Sampled a P) (g : Sampled a Q) :
    P = Q :=
  (roundtrip h).symm.trans ((congrArg (Measure.map encode) (binary_unique (decodes h)
    (decodes g))).trans (roundtrip g))

end Mimics.Binary

namespace Mimics
open Binary

theorem reference : ReferenceGoal := by
  intro a ha
  obtain ⟨P,h⟩ := exists_binary ha
  exact ⟨P.map encode, encodes h, fun _ hQ => sampled_unique hQ (encodes h)⟩

end Mimics

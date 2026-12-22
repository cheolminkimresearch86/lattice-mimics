module

public import Mimics.ThinLimit
public import Mimics.Patterns

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Thin
open Mimics.Cycle Binary MeasureTheory Filter Topology
variable {m l r : ℕ}
variable {M L t : ℕ → ℕ} {a p : ℝ}

variable {P Q : Measure Ω}

def intersectBits (xy : Ω × Ω) : Ω := fun j => xy.1 j && xy.2 j

theorem intersect_meas : Measurable intersectBits := by
  apply Measurable.of_eval
  intro j
  have h : Measurable fun xy : Ω × Ω => (xy.1 j,xy.2 j) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  exact (measurable_of_countable (fun z : Bool × Bool => z.1 && z.2)).comp h

theorem iid_hit (g : Retained 1 p Q) (I : Finset ℤ) :
    Q.real (hit I) = p^I.card := by rw [g.2,unit_minor,mul_one]

theorem iid_move (g : Retained 1 p Q) (k : ℤ) : Q.map (move k) = Q := by
  let _ := g.1
  let _ := (Measure.isProbabilityMeasure_map_iff (move_meas k).aemeasurable).mpr g.1
  apply hit_ext
  intro I
  have he : move k ⁻¹' hit I = hit (I.image (·+k)) := by
    ext x
    simp only [Set.mem_preimage, hit,Set.mem_ofPred_eq,move,Finset.forall_mem_image]
  rw [map_measureReal_apply (move_meas k) (hit_clopen _).1.measurableSet,he,
    iid_hit g,iid_hit g,card_image_of_injective _ (fun _ _ he => add_right_cancel he)]

theorem independent_thinning (h : DPP a P) (g : Retained 1 p Q) :
    Retained a p ((P.prod Q).map intersectBits) := by
  let _ := h.1
  let _ := g.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff intersect_meas.aemeasurable).mpr
    inferInstance,?_⟩
  intro I
  have he : intersectBits ⁻¹' hit I = (hit I) ×ˢ (hit I) := by
    ext xy
    simp [intersectBits,hit,forall_and]
  rw [map_measureReal_apply intersect_meas (hit_clopen I).1.measurableSet, he,
    Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
  change P.real (hit I) * Q.real (hit I) = _
  rw [iid_hit g,h.2,mul_comm]

theorem independent_realization (h : DPP a P) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ Q : Measure Ω, Retained 1 p Q ∧
      ∀ R, Retained a p R ↔ R = (P.prod Q).map intersectBits := by
  obtain ⟨R,hR⟩ := iid_exists hp hp1
  exact ⟨R,hR,fun S => ⟨fun hs => retained_unique hs (independent_thinning h hR),
    fun hs => hs.symm ▸ independent_thinning h hR⟩⟩

theorem stationary_retained (h : DPP a P) (g : Retained 1 p Q) (k : ℤ) :
    ((P.prod Q).map intersectBits).map (move k) = (P.prod Q).map intersectBits := by
  have he : move k ∘ intersectBits =
      intersectBits ∘ (Prod.map (move k) (move k)) := rfl
  let _ := h.1
  let _ := g.1
  rw [Measure.map_map (move_meas _) intersect_meas, he, ← Measure.map_map intersect_meas
    ((move_meas k).prodMap (move_meas k)),← Measure.map_prod_map P Q (move_meas _) (move_meas _), stationary h, iid_move g]

theorem iid_pattern (h : Retained 1 p Q) (S E : Finset ℤ) (hd : Disjoint E S) :
    Q.real (pattern id S E) = p^S.card * (1-p)^E.card := by
  let _ := h.1
  induction E using Finset.induction_on generalizing S with
  | empty =>
    have he : pattern id S ∅ = hit S := by ext; simp [hit,pattern]
    simp [he,iid_hit h]
  | @insert i E hi ih =>
    obtain ⟨hn,hd⟩ := Finset.disjoint_insert_left.mp hd
    have hsub : pattern id (insert i S) E ⊆ pattern id S E := by
      rintro x ⟨hx,hx'⟩
      exact ⟨fun j hj => hx j (Finset.mem_insert_of_mem hj), hx'⟩
    have he : pattern id S (insert i E) = pattern id S E \ pattern id (insert i S) E := by
      ext x
      simp only [pattern, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.forall_mem_insert]
      tauto
    rw [he, measureReal_sdiff hsub (pattern_meas _ _ _), ih S hd,
      ih _ (Finset.disjoint_insert_right.mpr ⟨hi,hd⟩),card_insert_of_notMem hi,
      card_insert_of_notMem hn,pow_succ,pow_succ]
    ring

end Mimics.Thin

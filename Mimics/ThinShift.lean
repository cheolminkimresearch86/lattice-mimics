module

public import Mimics.RetentionLimit
public import Mimics.BinaryConvergence

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Thin
open Mimics.Cycle Binary MeasureTheory Filter Topology
variable {m l r : ℕ}
variable {M L t : ℕ → ℕ} {a p : ℝ}

def rotation (hm : 0 < m) (k : ℤ) (i : Fin m) : Fin m := residue hm (i.val + k)

theorem rotation_inj (hm : 0 < m) (k : ℤ) : Function.Injective (rotation hm k) := by
  intro i j h
  have hd := (residue_eq hm _ _).mp h
  rw [add_sub_add_right_eq_sub] at hd
  have hl : |(i.val:ℤ) - j.val| < (m:ℤ) := by rw [abs_lt];omega
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  exact Fin.ext (by omega)

theorem rotate_image (hm : 0 < m) (k : ℤ) (I : Finset ℤ) :
    (I.image (· + k)).image (residue hm) = (I.image (residue hm)).map
      (Function.Embedding.mk _ (rotation_inj hm k)) := by
  rw [map_eq_image,image_image,image_image]
  refine image_congr fun i _ => ?_
  change residue hm (i+k) = residue hm ((residue hm i).val + k)
  rw [residue_eq,add_sub_add_right_eq_sub,residue_val]
  exact Int.dvd_self_sub_emod

theorem finite_shift (hm : 0 < m) (hl : l ≤ m) (ht : r ≤ l) (k : ℤ) (I : Finset ℤ) :
    finiteHit hm l r (I.image (·+k)) = finiteHit hm l r I := by
  have hw : Fixed (prob m l) l := by simpa [prob] using fixed_projection (fourier_orthogonal hl hm)
  rw [finiteHit,finiteHit,dist,rotate_image,exact_inclusion hw ht,exact_inclusion hw ht,card_map]
  congr 1
  apply Complex.ofReal_injective
  let J := I.image (residue hm)
  let f : Fin m ↪ Fin m := ⟨rotation hm k, rotation_inj hm k⟩
  rw [prob_inclusion hl hm,prob_inclusion hl hm,← Matrix.det_submatrix_equiv_self (equivMap f J)]
  congr 1
  ext i j
  change raw m l ((residue hm (i.val.val+k)).val - ((residue hm (j.val.val+k)).val : ℝ)) = _
  rw [residue_raw]
  simp

def law (hm : 0 < m) (l r : ℕ) : Measure Ω :=
  ∑ S, ENNReal.ofReal (dist m l r S) • Measure.dirac (Binary.lift hm S)

open scoped Classical in
theorem law_event (hm : 0 < m) (hl : l ≤ m) (ht : r ≤ l) (E : Set Ω) :
    (law hm l r).real E =
      ∑ S with Binary.lift hm S ∈ E, dist m l r S := by
  classical
  have h : law hm l r E = ENNReal.ofReal (∑ S with Binary.lift hm S ∈ E, dist m l r S) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => (fixed_dist hm hl ht).nn S),law,
      sum_apply]
    rw [sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases he : Binary.lift hm S ∈ E <;> simp [Measure.dirac_apply, he]
  rw [Measure.real, h, ENNReal.toReal_ofReal (sum_nonneg fun _ _ => (fixed_dist hm hl ht).nn _)]

theorem law_prob (hm : 0 < m) (hl : l ≤ m) (ht : r ≤ l) : IsProbabilityMeasure (law hm l r) := by
  have he : (law hm l r).real Set.univ = 1 := by
    rw [law_event hm hl ht]
    simpa using (fixed_dist hm hl ht).norm
  refine ⟨?_⟩
  exact (ENNReal.toReal_eq_one_iff _).mp he

theorem law_hit (hm : 0 < m) (hl : l ≤ m) (ht : r ≤ l) (I : Finset ℤ) :
    (law hm l r).real (hit I) = finiteHit hm l r I := by
  rw [law_event hm hl ht]
  simp only [lift_hit, finiteHit]

theorem law_stationary (hm : 0 < m) (hl : l ≤ m) (ht : r ≤ l) (k : ℤ) :
    (law hm l r).map (move k) = law hm l r := by
  let _ := law_prob hm hl ht
  let _ := (Measure.isProbabilityMeasure_map_iff (move_meas k).aemeasurable).mpr
    (law_prob hm hl ht)
  apply hit_ext
  intro I
  have he : move k ⁻¹' hit I = hit (I.image (·+k)) := by
    ext x
    simp only [Set.mem_preimage, hit,Set.mem_ofPred_eq,move,Finset.forall_mem_image]
  rw [map_measureReal_apply (move_meas _) (hit_clopen _).1.measurableSet,he,
    law_hit hm hl ht, law_hit hm hl ht, finite_shift hm hl ht]

end Mimics.Thin

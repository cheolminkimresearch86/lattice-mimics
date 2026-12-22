module

public import Mimics.CircleMean

@[expose] public section
noncomputable section
namespace Mimics.Frequency
open MeasureTheory Filter Topology Mimics.Gaps Mimics.Parity Mimics.Binary
variable {P : Measure Counts}

open Mimics.Thin

theorem subword_mean {U Q : Measure Ω} [IsProbabilityMeasure U] [IsProbabilityMeasure Q]
    (n : ℕ) (F : List Bool → ℝ) (hf : ∀ l r, l.Sublist r → F l ≤ F r) :
    (∫ N, F (configWord N n) ∂((U.prod Q).map intersectBits).map encode) ≤
     ∫ N, F (configWord N n) ∂U.map encode := by
  let A := encode ∘ intersectBits
  let B : Ω × Ω → Counts := encode ∘ Prod.fst
  have hA : Measurable A := encode_meas.comp intersect_meas
  have hB : Measurable B := encode_meas.comp measurable_fst
  have he : U.map encode = (U.prod Q).map B := by
    unfold B
    rw [← Measure.map_map encode_meas measurable_fst,Measure.map_fst_prod]
    simp
  have h1 := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure (U.prod Q))
  have h2 := (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure (U.prod Q))
  have h3 := obs_int (P := (U.prod Q).map A) F n
  have h4 := obs_int (P := (U.prod Q).map B) F n
  rw [Measure.map_map encode_meas intersect_meas,he,
    integral_map hA.aemeasurable h3.aestronglyMeasurable,
    integral_map hB.aemeasurable h4.aestronglyMeasurable]
  refine integral_mono (h3.comp_measurable hA) (h4.comp_measurable hB) fun x =>
    hf _ _ (List.Sublist.map _ (filter_mono ?_ _))
  intro i hi
  cases hx : x.1 i <;> simp [A,B,bits,encode,intersectBits,hx] at *

theorem ordered_bounds {Q : Measure Counts} (hp : StationaryBits P) (hq : StationaryBits Q)
    (n : ℕ) (hw : ∀ F : List Bool → ℝ, (∀ l r, l.Sublist r → F l ≤ F r) →
    (∫ N, F (configWord N n) ∂P) ≤ ∫ N, F (configWord N n) ∂Q) :
    0 ≤ (∫ N, score n N ∂Q) - (∫ N, score n N ∂P) ∧
    (∫ N, score n N ∂Q) - (∫ N, score n N ∂P) ≤ 2*n*(b Q 0-b P 0) := by
  let _ := hp.pr
  let _ := hq.pr
  constructor
  · apply sub_nonneg.mpr
    exact hw (fun l => line l)
      (fun _ _ h => by exact_mod_cast (sublist_line h).1)
  have hu (l r : List Bool) (h : l.Sublist r) :
      (2:ℝ)*l.length - line l ≤ 2*r.length - line r := by
    have ht : line r + 2*l.length ≤ 2*r.length + line l := by
      have := (sublist_line h).2
      have := h.length_le
      omega
    have hh : (line r:ℝ) + 2*l.length ≤ 2*r.length + line l := by exact_mod_cast ht
    linarith
  have he := hw (fun l => (2:ℝ)*l.length-line l) hu
  change (∫ N, (2:ℝ) * size n N - score n N ∂P) ≤ ∫ N, (2:ℝ)*size n N - score n N ∂Q at he
  have hs (R : Measure Counts) [IsProbabilityMeasure R] : Integrable (score n) R :=
    obs_int (fun l => line l) n
  have ht (R : Measure Counts) [IsProbabilityMeasure R] : Integrable (size n) R :=
    obs_int (fun l => l.length) n
  rw [integral_sub ((ht P).const_mul _) (hs P),integral_sub ((ht Q).const_mul _) (hs Q),
    integral_const_mul,integral_const_mul,Frequency.mean_size hp,Frequency.mean_size hq] at he
  linarith


theorem retained_size {a p : ℝ} {Q : Measure Ω} (hq : Retained a p Q) :
    b (Q.map encode) 0 = p*a := by
  have he : encode ⁻¹' run 0 = hit {0} := by
    ext x
    simp [run,vac,encode,hit]
    intro _ j hj hj'
    omega
  rw [b,map_measureReal_apply encode_meas (run_meas _),he,hq.2]
  let _ : Unique (↥({0} : Finset ℤ)) :=
    ⟨⟨⟨0,by simp⟩⟩,fun x => Subtype.ext (Finset.mem_singleton.mp x.2)⟩
  have hd := Matrix.det_unique (Matrix.of (fun i j : ↥({0} : Finset ℤ) => Kernel a i.val j.val))
  rw [Finset.card_singleton,pow_one]
  apply congrArg (p * ·)
  exact hd.trans (by simp [Matrix.of_apply, Kernel])

theorem mean_rate (h : StationaryBits P) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∫ N, score n N ∂P) atTop (𝓝 (rho P)) := by
  have ht := (gain_limit h).cesaro_smul
  simpa only [← mean_sum h,mean,smul_eq_mul] using ht

end Mimics.Frequency

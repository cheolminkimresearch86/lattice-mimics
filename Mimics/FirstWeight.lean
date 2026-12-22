module

public import Mimics.EarlierMarks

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

theorem labelled_mass (P : Measure Counts) (hμ : Fair μ) (hv : Expanding v)
    (hs : bag D = S.val) :
    ensemble P μ (noEarlier v A N n ∩ {w | keep (v n) w = (D : Set Slot)}) =
      ENNReal.ofReal (weight v A N n S) * ensemble P μ {w | keep (v n) w = (D : Set Slot)} := by
  obtain ⟨e,d⟩ := labelling hs
  rw [ensemble,Measure.prod_apply (noEarlier_meas.inter (keep_exact _ _)),
    Measure.prod_apply (keep_exact _ _),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro X
  have he : Prod.mk X ⁻¹' (noEarlier v A N n ∩ {w | keep (v n) w = (D : Set Slot)}) =
      draw e ⁻¹' decision v A N n S ∩ fiber X (v n) D := by
    ext x
    exact ⟨fun h => ⟨(decides hv d hs h.2).mp h.1,h.2⟩,
      fun h => ⟨(decides hv d hs (w:=(X,x)) h.2).mpr h.1,h.2⟩⟩
  rw [he]
  have hf := congrArg ENNReal.ofReal (fiber_rule hμ (hv.prob n) d
    (decision_meas (v:=v) (A:=A) (N:=N) (n:=n)) X)
  rw [ofReal_measureReal,ENNReal.ofReal_mul (conditional_bounds (hv.prob n) S _).1,
    ofReal_measureReal] at hf
  exact hf

theorem atom_split (hb : BoundedMeans P) (hμ : Fair μ) (hc : ProbCut χ)
    (S : Finset ℤ) {E : Set LabSpace} (hE : MeasurableSet E) :
    ensemble P μ (E ∩ {w | output χ w = S.val}) =
      ∑' D : {D : Finset Slot // bag D = S.val},
        ensemble P μ (E ∩ {w | keep χ w = (D.val : Set Slot)}) := by
  let Y := {D : Finset Slot // bag D = S.val}
  let H (D : Y) := E ∩ {w | keep χ w = (D.val : Set Slot)}
  have he : (E ∩ {w | output χ w = S.val}) =ᵐ[ensemble P μ] ⋃ D, H D := by
    filter_upwards [finite_keep hb hμ hc] with w hw
    exact ⟨fun h => Set.mem_iUnion.mpr ⟨⟨cut χ w,h.2⟩,h.1,(cut_eq _ hw).symm⟩,fun h => by
      obtain ⟨D,h1,h2⟩ := Set.mem_iUnion.mp h
      have ht : cut χ w = D.val := coe_injective ((cut_eq χ hw).trans h2)
      exact ⟨h1,show bag (cut χ w) = S.val by rw [ht];exact D.property⟩⟩
  rw [measure_congr he]
  apply measure_iUnion _ (fun D => hE.inter (keep_exact _ _))
  intro D F hd
  exact Set.disjoint_left.mpr fun w hw hf => hd (Subtype.ext
    (coe_injective ((show keep χ w = (D.val : Set Slot) from hw.2).symm.trans hf.2)))

def first (v : ℕ → ℤ → ℝ) (A : ℕ → Finset (Finset ℤ)) (N n : ℕ) (S : Finset ℤ) :=
  noEarlier v A N n ∩ {w | output (v n) w = S.val}

theorem first_meas : MeasurableSet (first v A N n S) :=
  noEarlier_meas.inter ((output_meas (v n)) (measurableSet_singleton S.val))

theorem first_weight (hb : BoundedMeans P) (hμ : Fair μ) (hv : Expanding v)
    (A : ℕ → Finset (Finset ℤ)) (N n : ℕ) (S : Finset ℤ) :
    (ensemble P μ).real (first v A N n S) =
      weight v A N n S * (retained P μ (v n)).real {S.val} := by
  have h := atom_split hb hμ (hv.prob n) S MeasurableSet.univ
  simp only [Set.univ_inter] at h
  rw [measureReal_def,first,atom_split hb hμ (hv.prob n) S noEarlier_meas,
    measureReal_def,retained,Measure.map_apply (output_meas _) (measurableSet_singleton _)]
  rw [show output (v n) ⁻¹' {S.val} = {w | output (v n) w = S.val} from rfl,h]
  have hel (D : {D : Finset Slot // bag D = S.val}) := labelled_mass (A:=A) (N:=N) (n:=n) P hμ hv D.property
  simp_rw [hel]
  rw [ENNReal.tsum_mul_left,ENNReal.toReal_mul,ENNReal.toReal_ofReal (weight_bounds hv _ _ _ _).1]

end Mimics.Endpoint

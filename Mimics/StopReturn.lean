module

public import Mimics.SuccessfulUnion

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

def timeAt (v : ℕ → ℤ → ℝ) (A : ℕ → Finset (Finset ℤ)) (N : ℕ) (w : LabSpace) : ℕ :=
  if index v A N w ≤ 2*N then index v A N w else N

def returned (v : ℕ → ℤ → ℝ) (A : ℕ → Finset (Finset ℤ)) (N : ℕ) (w : LabSpace) :=
  output (v (timeAt v A N w)) w

theorem evaluation_time (w : LabSpace) : timeAt v A N w ∈ Icc N (2*N) := by
  have h := index_hit (v:=v) (A:=A) (N:=N) w
  unfold hit at h
  simp only [timeAt,mem_Icc] at *
  split <;> omega

theorem time_meas : Measurable (timeAt v A N) :=
  Measurable.ite (measurableSet_le index_meas measurable_const) index_meas measurable_const

theorem returned_meas : Measurable (returned v A N) := by
  have hm : Measurable (fun p : LabSpace × ℕ => output (v p.2) p.1) :=
    measurable_from_prod_countable_left fun n => output_meas (v n)
  exact hm.comp (measurable_id.prodMk time_meas)

theorem returns_first {w : LabSpace} (hn : n ∈ Icc N (2*N)) (hs : S ∈ A n)
    (h : w ∈ first v A N n S) : returned v A N w = S.val := by
  rw [returned,timeAt,first_index hn hs h,ite_eq_left (mem_Icc.mp hn).2]
  exact h.2

theorem returns_failure {w : LabSpace} (h : w ∉ markedUnion v A N) :
    returned v A N w = output (v N) w := by
  rcases index_hit (v:=v) (A:=A) (N:=N) w with ⟨hi,he⟩ | hu
  · exact (h ⟨_,hi,he⟩).elim
  · simp [returned,timeAt,hu]

theorem first_sum [IsProbabilityMeasure P] (μ : ProbabilityMeasure Deck) (v : ℕ → ℤ → ℝ)
    (A : ℕ → Finset (Finset ℤ)) (N : ℕ) {E : Set LabSpace} (hE : MeasurableSet E) :
    (∑ n ∈ Icc N (2*N), ∑ S ∈ A n, (ensemble P μ).real (first v A N n S ∩ E)) =
      (ensemble P μ).real (markedUnion v A N ∩ E) := by
  let L (n) := ⋃ S ∈ A n, first v A N n S ∩ E
  have hm (n) : MeasurableSet (L n) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => first_meas.inter hE
  have hd : (↑(Icc N (2*N)) : Set ℕ).PairwiseDisjoint L := by
    intro n hn m hm h
    apply Set.disjoint_left.mpr
    intro w h1 h2
    obtain ⟨S,hs,h1⟩ := Set.mem_iUnion₂.mp h1
    obtain ⟨T,ht,h2⟩ := Set.mem_iUnion₂.mp h2
    exact h ((first_index hn hs h1.1).symm.trans (first_index hm ht h2.1))
  rw [union_first]
  simp only [Set.iUnion_inter]
  rw [measureReal_biUnion_finset hd (fun n _ => hm n) (fun _ _ => measure_ne_top _ _)]
  refine sum_congr rfl fun n _ => ?_
  have hd' : (A n : Set (Finset ℤ)).PairwiseDisjoint (fun S => first v A N n S ∩ E) := by
    intro S _ T _ h
    exact Set.disjoint_left.mpr fun w h1 h2 => h (eq_of_veq
      ((show output (v n) w = S.val from h1.1.2).symm.trans h2.1.2))
  exact (measureReal_biUnion_finset hd' (fun _ _ => first_meas.inter hE) (fun _ _ => measure_ne_top _ _)).symm

theorem stop (ha : 0 < a) (K : Mask a B) (hp : Sampled a P) (hμ : Fair μ)
    (A : ℕ → Finset (Finset ℤ)) (N : ℕ) :
    survival K * P.real (rawUnion A N) ≤
      ∑ n ∈ Icc N (2*N), ∑ S ∈ A n, (ensemble P μ).real (first K.profile A N n S) := by
  let _ := hp.1
  have hh := first_sum (P:=P) μ K.profile A N MeasurableSet.univ
  simp only [Set.inter_univ] at hh
  exact (survival_bound ha K hp hμ A N).trans_eq hh.symm

end Mimics.Endpoint

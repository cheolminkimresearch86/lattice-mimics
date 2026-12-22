module

public import Mimics.ExactWindow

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

def rawUnion (A : ℕ → Finset (Finset ℤ)) (N : ℕ) :=
  {X : Counts | ∃ n ∈ Icc N (2*N), snapshot n X ∈ A n}

def markedUnion (v : ℕ → ℤ → ℝ) (A : ℕ → Finset (Finset ℤ)) (N : ℕ) :=
  {w : LabSpace | ∃ n ∈ Icc N (2*N), output (v n) w ∈ patterns (A n)}

theorem raw_meas : MeasurableSet (rawUnion A N) := by
  rw [show rawUnion A N = ⋃ i ∈ Icc N (2*N), snapshot i ⁻¹' (A i : Set (Finset ℤ)) by
    ext;simp [rawUnion]]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    (Set.to_countable _).measurableSet.preimage (snapshot_meas _)

theorem marked_meas : MeasurableSet (markedUnion v A N) := by
  rw [show markedUnion v A N = ⋃ i ∈ Icc N (2*N), output (v i) ⁻¹' patterns (A i) by
    ext;simp [markedUnion]]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    (Set.to_countable _).measurableSet.preimage (output_meas _)

theorem survival_bound (ha : 0 < a) (K : Mask a B) (hp : Sampled a P) (hμ : Fair μ)
    (A : ℕ → Finset (Finset ℤ)) (N : ℕ) :
    survival K * P.real (rawUnion A N) ≤ (ensemble P μ).real (markedUnion K.profile A N) := by
  let _ := hp.1
  have hu : 0 < survival K := exp_pos _
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : (0:ℝ) ≤
    (ensemble P μ).real (markedUnion K.profile A N))).mp
  rw [ENNReal.ofReal_mul hu.le,ofReal_measureReal,ofReal_measureReal,ensemble,
    Measure.prod_apply marked_meas,←lintegral_indicator_const raw_meas]
  apply lintegral_mono_ae
  filter_upwards [hp.2.1] with X hX
  by_cases h : X ∈ rawUnion A N
  · rw [Set.indicator_of_mem h]
    obtain ⟨i,hi,hS⟩ := h
    have hl := ENNReal.ofReal_le_ofReal (exact_mass K ha hμ i)
    rw [ofReal_measureReal] at hl
    apply hl.trans
    apply measure_mono
    intro x hx
    exact ⟨i,hi,mem_patterns.mpr ⟨_,hS,unthinned K hx hX⟩⟩
  · rw [Set.indicator_of_notMem h];exact bot_le

def hit (v : ℕ → ℤ → ℝ) (A : ℕ → Finset (Finset ℤ)) (N : ℕ) (w : LabSpace) (n : ℕ) :=
  n ∈ Icc N (2*N) ∧ output (v n) w ∈ patterns (A n) ∨ n = 2*N+1

theorem hit_exists (v : ℕ → ℤ → ℝ) (A : ℕ → Finset (Finset ℤ)) (N : ℕ) (w : LabSpace) :
    ∃ n, hit v A N w n := ⟨_,Or.inr rfl⟩

open scoped Classical in
def index (v : ℕ → ℤ → ℝ) (A : ℕ → Finset (Finset ℤ)) (N : ℕ) (w : LabSpace) :=
  Nat.find (hit_exists v A N w)

theorem index_meas : Measurable (index v A N) := by
  classical
  apply measurable_find (hit_exists v A N)
  intro i
  by_cases hi : i ∈ Icc N (2*N)
  · have hn : i ≠ 2*N+1 := by have := mem_Icc.mp hi;omega
    simp only [hit,hi,true_and,hn,or_false]
    exact (Set.to_countable (patterns (A i))).measurableSet.preimage (output_meas (v i))
  · by_cases he : i = 2*N+1 <;> simp [hit,hi,he]

theorem index_hit (w : LabSpace) : hit v A N w (index v A N w) := by
  classical
  exact Nat.find_spec (hit_exists v A N w)

theorem index_min {w : LabSpace} (h : hit v A N w n) : index v A N w ≤ n := by
  classical
  exact Nat.find_min' (hit_exists v A N w) h

theorem first_index {w : LabSpace} (hn : n ∈ Icc N (2*N)) (hs : S ∈ A n)
    (h : w ∈ first v A N n S) : index v A N w = n := by
  apply le_antisymm (index_min (Or.inl ⟨hn,mem_patterns.mpr ⟨_,hs,h.2⟩⟩))
  have hh := mem_Icc.mp hn
  rcases index_hit (v:=v) (A:=A) (N:=N) w with ⟨hi,he⟩ | ht
  · exact le_of_not_gt fun hlt => h.1 _ (mem_Ico.mpr ⟨(mem_Icc.mp hi).1,hlt⟩) he
  · omega

theorem union_first : markedUnion v A N =
    ⋃ n ∈ Icc N (2*N), ⋃ S ∈ A n, first v A N n S := by
  ext w
  simp only [Set.mem_iUnion,exists_prop]
  constructor
  · rintro ⟨j,hj,h⟩
    have hu := index_min (v:=v) (A:=A) (N:=N) (w:=w) (n:=j) (Or.inl ⟨hj,h⟩)
    have ht := mem_Icc.mp hj
    rcases index_hit (v:=v) (A:=A) (N:=N) w with ⟨hi,he⟩ | he
    · obtain ⟨T,hT,hv⟩ := mem_patterns.mp he
      refine ⟨_,hi,T,hT,?_,hv⟩
      intro m hm hp
      have hd := mem_Ico.mp hm
      exact not_lt_of_ge (index_min (v:=v) (A:=A) (N:=N) (w:=w) (n:=m)
        (Or.inl ⟨mem_Icc.mpr ⟨hd.1,by omega⟩,hp⟩)) hd.2
    · omega
  · rintro ⟨j,hj,T,hT,h⟩
    exact ⟨j,hj,mem_patterns.mpr ⟨T,hT,h.2⟩⟩

end Mimics.Endpoint

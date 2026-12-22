module

public import Mimics.MarkBlocks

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

structure Labelling (D : Finset Slot) (S : Finset ℤ) (e : S → Slot) : Prop where
  site : ∀ i, (e i).1 = i.val
  covers : ∀ l, l ∈ D ↔ ∃ i, e i = l

variable {e : S → Slot}
theorem Labelling.inj (d : Labelling D S e) : Function.Injective e := by
  intro i j h
  exact Subtype.ext ((d.site i).symm.trans ((congrArg Prod.fst h).trans (d.site j)))

theorem Labelling.mem (d : Labelling D S e) (i) : e i ∈ D :=
  (d.covers _).mpr ⟨i,rfl⟩

theorem labelling (h : bag D = S.val) : ∃ e, Labelling D S e := by
  have hh (i : S) : ∃ l ∈ D, l.1 = i.val := by
    have hm : i.val ∈ bag D := h.symm ▸ i.property
    exact Multiset.mem_map.mp hm
  choose e he hi using hh
  refine ⟨e,hi,fun l => ⟨fun hl => ?_,?_⟩⟩
  · have hm : l.1 ∈ bag D := Multiset.mem_map.mpr ⟨l,hl,rfl⟩
    let i : S := ⟨l.1,show l.1 ∈ S.val from h ▸ hm⟩
    have hn : (D.val.map Prod.fst).Nodup := show (bag D).Nodup from h.symm ▸ S.nodup
    exact ⟨i,Multiset.inj_on_of_nodup_map hn _ (he _) _ hl (hi i)⟩
  · rintro ⟨i,rfl⟩;exact he _

def gate (χ : ℤ → ℝ) (S : Finset ℤ) : Set (S → unitInterval) :=
  {x | ∀ i : S, (x i:ℝ) ≤ χ i.val}

theorem gate_meas (χ : ℤ → ℝ) (S : Finset ℤ) : MeasurableSet (gate χ S) := by
  simp only [gate,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le
    (measurable_subtype_coe.comp (measurable_pi_apply i)) measurable_const

theorem gate_pos (hc : ProbCut χ) (S : Finset ℤ) : 0 < (cubes S).real (gate χ S) := by
  let b (i : S) : unitInterval := ⟨χ i.val,(hc.pos _).le,hc.cap _⟩
  have he : gate χ S = Set.univ.pi (fun i : S => Set.Iic (b i)) := by
    ext x
    exact ⟨fun h i _ => h i,fun h i => h i trivial⟩
  rw [measureReal_def,cubes,he,Measure.pi_pi,ENNReal.toReal_prod]
  apply prod_pos
  intro i _
  rw [unitInterval.volume_Iic,ENNReal.toReal_ofReal (b i).property.1]
  exact hc.pos _

def conditional (χ : ℤ → ℝ) (S : Finset ℤ) (E : Set (S → unitInterval)) :=
  (cubes S).real (E ∩ gate χ S) / (cubes S).real (gate χ S)

theorem conditional_bounds (hc : ProbCut χ) (S : Finset ℤ) (E : Set (S → unitInterval)) :
    conditional χ S E ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg measureReal_nonneg measureReal_nonneg,
   (div_le_one (gate_pos hc _)).mpr (measureReal_mono Set.inter_subset_right)⟩

def fiber (X : Counts) (χ : ℤ → ℝ) (D : Finset Slot) :=
  {x : Deck | keep χ (X,x) = (D : Set Slot)}

theorem fiber_rule (hμ : Fair μ) (hc : ProbCut χ) (d : Labelling D S e)
    {E : Set (S → unitInterval)} (hE : MeasurableSet E) (X : Counts) :
    (μ : Measure Deck).real (draw e ⁻¹' E ∩ fiber X χ D) =
      conditional χ S E * (μ : Measure Deck).real (fiber X χ D) := by
  by_cases hx : X ∈ live D
  · let g (l : Slot) := if l ∈ D ∨ X l.1 ≤ l.2 then (Set.univ : Set unitInterval)
      else {u : unitInterval | χ l.1 < (u:ℝ)}
    have hg (l) : MeasurableSet (g l) := by
      unfold g;split
      · exact MeasurableSet.univ
      · exact measurableSet_lt measurable_const measurable_subtype_coe
    have hd (i) : g (e i) = Set.univ := ite_eq_left (Or.inl (d.mem i))
    have he : fiber X χ D = draw e ⁻¹' gate χ S ∩ {x | ∀ l, x l ∈ g l} := by
      ext x
      change keep χ (X,x) = (D : Set Slot) ↔ _ ∧ _
      constructor
      · intro h
        constructor
        · intro i
          have ht : e i ∈ keep χ (X,x) := h.symm ▸ (show e i ∈ (D:Set Slot) from d.mem i)
          exact (d.site i) ▸ ht.2
        · intro l
          unfold g
          split
          · trivial
          · rename_i hn
            rw [not_or,not_le] at hn
            exact lt_of_not_ge fun hl => hn.1 (show l ∈ (D:Set Slot) from
              h ▸ (show l ∈ keep χ (X,x) from ⟨hn.2,hl⟩))
      · rintro ⟨h1,h2⟩
        ext l
        constructor
        · intro hl
          by_contra hh
          have ht := h2 l
          rw [show g l = _ from ite_eq_right (not_or.mpr ⟨hh,not_le.mpr hl.1⟩)] at ht
          exact not_lt_of_ge hl.2 ht
        · intro hl
          refine ⟨hx l hl,?_⟩
          obtain ⟨i,rfl⟩ := (d.covers l).mp hl
          rw [d.site]
          exact h1 i
    rw [he,←Set.inter_assoc,←Set.preimage_inter,independent_block hμ d.inj
      (hE.inter (gate_meas _ _)) hg hd,independent_block hμ d.inj (gate_meas _ _) hg hd,
      conditional,←mul_assoc,div_mul_cancel₀ _ (gate_pos hc _).ne']
  · have he : fiber X χ D = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x h
      apply hx
      intro l hl
      exact (show l ∈ keep χ (X,x) from
        (show keep χ (X,x) = (D : Set Slot) from h).symm ▸ (show l ∈ (D:Set Slot) from hl)).1
    simp [he]

end Mimics.Endpoint

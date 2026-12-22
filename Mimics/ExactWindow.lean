module

public import Mimics.BoundaryLoss
public import Mimics.FirstWeight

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

variable (K : Mask a B)

def side (K : Mask a B) (n : ℕ) (j : ℤ) : Set unitInterval :=
  {t | (t:ℝ) ≤ K.profile n j ↔ j ∈ win n}

def exactWindow (K : Mask a B) (n : ℕ) :=
  {x : Deck | ∀ j : ℤ, (x (j,0):ℝ) ≤ K.profile n j ↔ j ∈ win n}

theorem side_meas (n : ℕ) (j : ℤ) : MeasurableSet (side K n j) := by
  have ht : MeasurableSet {t : unitInterval | (t:ℝ) ≤ K.profile n j} :=
    measurableSet_le measurable_subtype_coe measurable_const
  by_cases hj : j ∈ win n
  · simpa only [side,hj,iff_true] using ht
  · simp only [side,hj,iff_false];exact ht.compl

theorem side_mass (ha : 0 < a) (n : ℕ) (j : ℤ) :
    volume.real (side K n j) = success K n j := by
  have h := (K.valid ha).prob n
  let b : unitInterval := ⟨K.profile n j,(h.pos _).le,h.cap _⟩
  have ht : volume.real (Set.Iic b) = K.profile n j := by
    rw [measureReal_def,unitInterval.volume_Iic,ENNReal.toReal_ofReal b.property.1]
  by_cases hj : j ∈ win n
  · simp only [side,success,hj,iff_true,ite_true];exact ht
  · simp only [side,success,hj,iff_false,ite_false]
    change volume.real (Set.Iic b)ᶜ = _
    rw [probReal_compl_eq_one_sub measurableSet_Iic,ht]

theorem exact_mass (ha : 0 < a) (hμ : Fair μ) (n : ℕ) :
    survival K ≤ (μ : Measure Deck).real (exactWindow K n) := by
  let f : ℤ → Slot := fun j => (j,0)
  let U (R : Finset ℤ) := constraints (side K n) f R
  have hm (R) : MeasurableSet (U R) := constraints_meas (side_meas K n) _ _
  have hu : Antitone U := fun _ _ h _ hw i hi => hw i (h hi)
  have he : (⋂ R, U R) = exactWindow K n := by
    ext x
    exact ⟨fun h j => Set.mem_iInter.mp h {j} j (mem_singleton_self _),
      fun h => Set.mem_iInter.mpr fun _ i _ => h i⟩
  rw [←he,measureReal_def]
  apply ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (μ:=(μ : Measure Deck)) (fun R => (hm R).nullMeasurableSet) hu
      ⟨∅,measure_ne_top _ _⟩))
  apply Eventually.of_forall
  intro R
  let e : R → Slot := fun j => f j
  have hj : Function.Injective e := fun i j h => Subtype.ext (congrArg Prod.fst h)
  have ht : U R = draw e ⁻¹' Set.univ.pi (fun i : R => side K n i.val) := by
    ext x
    exact ⟨fun h i _ => h _ i.property,fun h i hi => h ⟨i,hi⟩ trivial⟩
  change survival K ≤ ((μ : Measure Deck) (U R)).toReal
  rw [ht,(draw_fair hμ hj).measure_preimage
    (MeasurableSet.univ_pi fun _ => side_meas K n _).nullMeasurableSet,cubes,
    Measure.pi_pi,ENNReal.toReal_prod]
  have hp := success_prod K ha n R
  rw [prod_subtype R (fun _ => Iff.rfl)] at hp
  exact hp.trans_eq (prod_congr rfl fun i _ => (side_mass K ha n i.val).symm)

def snapshot (n : ℕ) (X : Counts) := (win n).filter fun i => X i = 1

theorem snapshot_meas (n : ℕ) : Measurable (snapshot n) := by
  have ht (S) : MeasurableSet {X | snapshot n X = S} := by
    simp only [snapshot,Finset.ext_iff,mem_filter,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    have hm : MeasurableSet {X : Counts | X j = 1} := measurable_pi_apply j (measurableSet_singleton _)
    by_cases hj : j ∈ win n
    · simp only [hj,true_and]
      by_cases hs : j ∈ S
      · simp only [hs,iff_true];exact hm
      · simp only [hs,iff_false];exact hm.compl
    · by_cases hs : j ∈ S <;> simp [hj,hs]
  intro E _
  rw [show snapshot n ⁻¹' E = ⋃ S ∈ E, {X | snapshot n X = S} by ext;simp]
  exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => ht S

theorem unthinned {x : Deck} (hx : x ∈ exactWindow K n) {X : Counts}
    (hX : ∀ j, X j ≤ 1) : output (K.profile n) (X,x) = (snapshot n X).val := by
  let e : ℤ ↪ Slot := ⟨fun i => (i,0),fun _ _ h => congrArg Prod.fst h⟩
  let D := (snapshot n X).map e
  have ht : keep (K.profile n) (X,x) = (D:Set Slot) := by
    ext ⟨j,k⟩
    change (k < X j ∧ (x (j,k):ℝ) ≤ K.profile n j) ↔ (j,k) ∈ (snapshot n X).map e
    simp only [Finset.mem_map,snapshot,mem_filter]
    change _ ↔ ∃ i, (i ∈ win n ∧ X i = 1) ∧ ((i,0) : Slot) = (j,k)
    simp only [Prod.mk.injEq]
    have hj := hX j
    constructor
    · rintro ⟨h1,h2⟩
      have : k = 0 := by omega
      subst k
      exact ⟨j,⟨(hx j).mp h2,by omega⟩,rfl,rfl⟩
    · rintro ⟨i,⟨h1,h2⟩,rfl,rfl⟩
      exact ⟨by omega,(hx _).mpr h1⟩
  have hf : (keep (K.profile n) (X,x)).Finite := ht.symm ▸ D.finite_toSet
  have he : cut (K.profile n) (X,x) = D := coe_injective ((cut_eq _ hf).trans ht)
  rw [output,he,bag]
  change ((snapshot n X).val.map e).map Prod.fst = _
  rw [Multiset.map_map]
  exact Multiset.map_id _

end Mimics.Endpoint

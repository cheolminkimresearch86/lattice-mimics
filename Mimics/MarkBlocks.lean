module

public import Mimics.MaskLeak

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

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def cubes (ι : Type) [Fintype ι] := Measure.pi (fun _ : ι => (volume : Measure unitInterval))
instance cube_prob : IsProbabilityMeasure (cubes ι) := by unfold cubes;infer_instance

def draw (e : ι → Slot) (x : Deck) : ι → unitInterval := fun i => x (e i)
omit [Fintype ι] in
theorem draw_meas (e : ι → Slot) : Measurable (draw e) :=
  Measurable.of_eval fun i => measurable_pi_apply (e i)

theorem draw_fair (hμ : Fair μ) {e : ι → Slot} (he : Function.Injective e) :
    MeasurePreserving (draw e) (μ : Measure Deck) (cubes ι) := by
  classical
  let R := univ.image e
  let f : ι → R := fun i => ⟨e i,mem_image_of_mem e (mem_univ _)⟩
  have hf : Function.Injective f := fun _ _ h => he (congrArg Subtype.val h)
  let g : (R → unitInterval) → ι → unitInterval := fun x i => x (f i)
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have h := congrArg (fun p : ProbabilityMeasure (R → unitInterval) => (p : Measure (R → unitInterval))) (hμ R)
  change (μ : Measure Deck).map (showMarks R) = cubes R at h
  refine ⟨draw_meas _,?_⟩
  change (μ : Measure Deck).map (g ∘ showMarks R) = _
  rw [←Measure.map_map hg (show_cont R).measurable,h]
  symm
  apply Measure.pi_eq
  intro U hU
  let V := Function.extend f U (fun _ => Set.univ)
  have ht : g ⁻¹' Set.univ.pi U = (↑(univ.image f) : Set R).pi V := by
    ext x
    change (∀ i ∈ (Set.univ : Set ι), x (f i) ∈ U i) ↔ _
    simp only [Set.mem_pi,V,Set.mem_univ,mem_coe,forall_mem_image,mem_univ,hf.extend_apply]
  rw [Measure.map_apply hg (MeasurableSet.univ_pi hU),ht,cubes,Measure.pi_pi_finset,
    prod_image hf.injOn]
  simp only [V,hf.extend_apply]

theorem draw_pair (hμ : Fair μ) {e : ι → Slot} {f : κ → Slot}
    (he : Function.Injective e) (hf : Function.Injective f) (hd : ∀ i j, e i ≠ f j)
    {E : Set (ι → unitInterval)} {F : Set (κ → unitInterval)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (μ : Measure Deck) (draw e ⁻¹' E ∩ draw f ⁻¹' F) = cubes ι E * cubes κ F := by
  let g : ι ⊕ κ → Slot := Sum.elim e f
  have hg : Function.Injective g := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (he h)
    · exact (hd i j h).elim
    · exact (hd j i h.symm).elim
    · exact congrArg Sum.inr (hf h)
  have ht := (measurePreserving_sumPiEquivProdPi (X:=fun _ : ι ⊕ κ => unitInterval)
    (fun _ => volume)).comp (draw_fair hμ hg)
  exact (ht.measure_preimage (hE.prod hF).nullMeasurableSet).trans (Measure.prod_prod E F)

def constraints {α : Type} (g : α → Set unitInterval) (e : α → Slot) (J : Finset α) :=
  {x : Deck | ∀ i ∈ J, x (e i) ∈ g i}

theorem constraints_meas {α : Type} [Countable α] {g : α → Set unitInterval}
    (hg : ∀ l, MeasurableSet (g l)) (e : α → Slot) (J : Finset α) :
    MeasurableSet (constraints g e J) := by
  simp only [constraints,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (hg i).preimage (measurable_pi_apply _)

theorem independent_block (hμ : Fair μ) {e : ι → Slot} (he : Function.Injective e)
    {E : Set (ι → unitInterval)} (hE : MeasurableSet E)
    {g : Slot → Set unitInterval} (hg : ∀ l, MeasurableSet (g l))
    (hd : ∀ i, g (e i) = Set.univ) :
    (μ : Measure Deck).real (draw e ⁻¹' E ∩ {x | ∀ l, x l ∈ g l}) =
      (cubes ι).real E * (μ : Measure Deck).real {x | ∀ l, x l ∈ g l} := by
  classical
  let U (R : Finset Slot) := constraints g id R
  have hm (R) : MeasurableSet (U R) := constraints_meas hg _ _
  have hu : Antitone U := fun _ _ h _ hw i hi => hw i (h hi)
  have hall : (⋂ R, U R) = {x | ∀ l, x l ∈ g l} := by
    ext x
    exact ⟨fun h l => Set.mem_iInter.mp h {l} l (mem_singleton_self _),
      fun h => Set.mem_iInter.mpr fun _ i _ => h i⟩
  have hf (R) : (μ : Measure Deck) (draw e ⁻¹' E ∩ U R) =
      cubes ι E * (μ : Measure Deck) (U R) := by
    let D := R \ univ.image e
    let F := Set.univ.pi (fun l : D => g l.val)
    have hF : MeasurableSet F := MeasurableSet.univ_pi fun _ => hg _
    have hh : U R = draw (@Subtype.val Slot (· ∈ D)) ⁻¹' F := by
      ext x
      change (∀ l ∈ R, x l ∈ g l) ↔ ∀ l : D, l ∈ Set.univ → x l.val ∈ g l.val
      refine ⟨fun h l _ => h _ (mem_sdiff.mp l.property).1,?_⟩
      intro h l hl
      by_cases h1 : l ∈ univ.image e
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h1
        rw [hd];trivial
      · exact h ⟨l,mem_sdiff.mpr ⟨hl,h1⟩⟩ trivial
    rw [hh,draw_pair hμ he Subtype.val_injective _ hE hF,
      (draw_fair hμ Subtype.val_injective).measure_preimage hF.nullMeasurableSet]
    intro i l hi
    exact (mem_sdiff.mp l.property).2 (mem_image.mpr ⟨i,mem_univ _,hi⟩)
  have ht (W : Finset Slot → Set Deck) (hw : ∀ R, MeasurableSet (W R)) (ha : Antitone W) :
      Tendsto (fun R => (μ : Measure Deck).real (W R)) atTop
        (𝓝 ((μ : Measure Deck).real (⋂ R, W R))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (fun R => (hw R).nullMeasurableSet) ha
        ⟨∅,measure_ne_top _ _⟩)
  have h1 := ht (fun R => draw e ⁻¹' E ∩ U R)
    (fun R => (hE.preimage (draw_meas e)).inter (hm R))
    (fun _ _ h => Set.inter_subset_inter_right _ (hu h))
  rw [←Set.inter_iInter,hall] at h1
  have h2 := (ht U hm hu).const_mul ((cubes ι).real E)
  rw [hall] at h2
  exact tendsto_nhds_unique h1 (h2.congr (fun R => by
    simp only [measureReal_def,hf,ENNReal.toReal_mul]))

end Mimics.Endpoint

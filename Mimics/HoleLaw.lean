module

public import Mimics.HoleTest
public import Mimics.Lemma31
public import Mimics.Sample

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
open Set
variable {X : Measure Config} {B a b : ℝ}
open scoped ENNReal

theorem no_label {C : Config} (hc : C.count (Ioo a b) = 0) (l : C.Label) :
    l.1 ∉ Ioo a b := by
  rw [Config.count_eq_labelSum,tsum_eq_zero_iff] at hc
  intro hl
  have he := hc l
  rw [indicator_of_mem hl] at he
  exact one_ne_zero he

theorem statistic_nonneg {C : Config} {r : ℕ} {F : Coordinates r → ℂ}
    (hs : Summable (fun l : Fin r ↪ C.Label => F (fun i => (l i).1)))
    (hp : ∀ x : Coordinates r, (∀ i, x i ∉ Ioo a b) → 0 ≤ (F x).re)
    (hc : ∀ l : C.Label, l.1 ∉ Ioo a b) : 0 ≤ (C.factorialSum F).re := by
  rw [Config.factorialSum,Complex.re_tsum hs]
  exact tsum_nonneg fun l => hp _ (fun i => hc (l i))

theorem prescribed (hb : 0 < B) (hm : Mimic B X) (hh : PrescribedHole X a b) :
    b-a ≤ 1/(1+B) := by
  by_contra! hn
  obtain ⟨r,hr,F,hf,he,hp⟩ := negative_test hb hn
  obtain ⟨hs,hi,ht⟩ := hm.2 r hr F hf
  have hh' : (∫ C, (C.factorialSum F).re ∂X) = (∫ C, C.factorialSum F ∂X).re := integral_re hi
  rw [← ht,← hh'] at he
  apply he.not_ge
  refine integral_nonneg_of_ae ?_
  filter_upwards [hs,hh] with C hC h
  exact statistic_nonneg hC hp (no_label h)

theorem gap_int (ha : 0 < a) (N : Counts) (n : ℤ) (l : (grid ha 0 N).Label) :
    l.1 - (n:ℝ)*a ∉ Ioo 0 a := by
  have h : l.1 ∈ Set.range (site a 0) := by
    by_contra hn
    exact (Nat.not_lt_zero _ (l.2.isLt.trans_eq (grid_off ha 0 N hn)))
  obtain ⟨j,hj⟩ := h
  rw [← hj,site,add_zero]
  intro ht
  have h1 : (n:ℝ) < j := by nlinarith [ht.1]
  have h2 : (j:ℝ) < n+1 := by nlinarith [ht.2]
  have ha' : n < j := by exact_mod_cast h1
  have hb' : j < n+1 := by exact_mod_cast h2
  omega

theorem grid_hole (ha : 0 < a) (P : Measure Counts) : PrescribedHole (fixed ha 0 P) 0 a := by
  refine (embedding_grid ha 0).ae_map_iff.mpr (ae_of_all _ fun N => ?_)
  rw [Config.count_eq_labelSum]
  apply tsum_eq_zero_iff.mpr
  intro l
  exact indicator_of_notMem (by simpa using gap_int ha N 0 l) _

theorem zero_phase (ha : 0 < a) {P : Measure Counts} (hp : IsProbabilityMeasure P) :
    ∃ J, JointLaw J ∧ physical ha J = fixed ha 0 P := by
  let f := fun N : Counts => ((0:ℝ),N)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  refine ⟨P.map f,⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hp,?_⟩,?_⟩
  · exact (ae_map_iff hf.aemeasurable (measurable_fst measurableSet_Ico)).mpr
      (ae_of_all _ fun _ => ⟨le_rfl,zero_lt_one⟩)
  · rw [physical,Measure.map_map (grid_measurable ha) hf]
    rfl


end Mimics.Hole

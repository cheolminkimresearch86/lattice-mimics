module

public import Mimics.KPartitions

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

open scoped ContDiff
variable {n : ℕ} {s t : ℝ} {X : Measure Config}

structure Probe (s t : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  off : ∀ x, x ∉ Set.Icc s t → f x = 0

def obs (q : Probe s t) (C : Config) : ℝ := ∑ l : ↥(labelsIn C s t), q.f l.val.1

def mixed (q : Probe s t) (p : Setoid (Fin n)) (x : Coordinates (slots p)) : ℂ :=
  ((∏ i, q.f (x (code p i)) : ℝ):ℂ)

theorem mixed_off (q : Probe s t) (p : Setoid (Fin n)) {x : Coordinates (slots p)}
    (hn : mixed q p x ≠ 0) (j : Fin (slots p)) : x j ∈ Set.Icc s t := by
  obtain ⟨i,rfl⟩ := code_onto p j
  by_contra hx
  exact hn (by rw [mixed,prod_eq_zero (mem_univ i) (q.off _ hx),Complex.ofReal_zero])

theorem mixed_test (q : Probe s t) (p : Setoid (Fin n)) :
    ∃ F : Test (slots p), ⇑F = mixed q p := by
  have hs : ContDiff ℝ ∞ (mixed q p) := by
    refine Complex.ofRealCLM.contDiff.comp ?_
    have hh (I : Finset (Fin n)) : ContDiff ℝ ∞ (fun x : Coordinates (slots p) => ∏ i ∈ I, q.f (x (code p i))) := by
      induction I using Finset.induction_on with
      | empty => simp only [prod_empty]; exact contDiff_const
      | @insert i I hi ih =>
        simp only [prod_insert hi]
        exact (q.smooth.comp (show ContDiff ℝ ∞ (fun x : Coordinates (slots p) => x (code p i)) by fun_prop)).mul ih
    exact hh univ
  have hc : HasCompactSupport (mixed q p) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi (fun _ => isCompact_Icc (a:=s) (b:=t)))
    (fun _ hx j _ => mixed_off q p hx j)
  exact ⟨Work2.schwartzOfCompactSmooth _ hs hc,rfl⟩

theorem mixed_eval (q : Probe s t) (p : Setoid (Fin n)) (C : Config) :
    C.factorialSum (mixed q p) =
      ((∑ l : Fin (slots p) ↪ ↥(labelsIn C s t), ∏ i, q.f (l (code p i)).val.1 : ℝ):ℂ) := by
  classical
  let L := ↥(labelsIn C s t)
  let e (l : Fin (slots p) ↪ L) : Fin (slots p) ↪ C.Label := l.trans (Function.Embedding.subtype _)
  have he : Function.Injective e := by
    intro a b hab
    exact Function.Embedding.ext fun i => Subtype.ext (DFunLike.congr_fun hab i)
  let g (l : Fin (slots p) ↪ C.Label) := mixed q p (fun i => (l i).1)
  have hh : Function.support g ⊆ Set.range e := by
    intro l hl
    have hm (i) : l i ∈ labelsIn C s t := (labelsIn_mem _ _ _ _).mpr (mixed_off q p hl i)
    let l' : Fin (slots p) ↪ L := ⟨fun j => ⟨l j,hm j⟩,
      fun _ _ h => l.injective (congrArg Subtype.val h)⟩
    exact ⟨l',rfl⟩
  rw [Config.factorialSum,←he.tsum_eq hh,tsum_fintype,Complex.ofReal_sum]
  rfl

theorem power_formula (q : Probe s t) (n : ℕ) (C : Config) :
    obs q C ^ n = ∑ p ∈ (parts n).elems, (C.factorialSum (mixed q p)).re := by
  unfold obs
  rw [expand]
  apply sum_congr rfl
  intro p _
  rw [mixed_eval,Complex.ofReal_re]

theorem mixed_int (h : KLaw X) (q : Probe s t) (hn : 0 < n) (p : Setoid (Fin n)) :
    Integrable (fun C => (C.factorialSum (mixed q p)).re) X := by
  obtain ⟨F,hF⟩ := mixed_test q p
  rw [←hF]
  exact (full_order h (slots_pos hn p) F).2.re

theorem obs_int (h : KLaw X) (q : Probe s t) : Integrable (obs q) X := by
  have he : obs q = fun C => ∑ p ∈ (parts 1).elems, (C.factorialSum (mixed q p)).re :=
    funext fun C => (pow_one _).symm.trans (power_formula q 1 C)
  rw [he]
  exact integrable_finsetSum _ fun p _ => mixed_int h q zero_lt_one p

theorem obs_moments (h : KLaw X) (w : ℝ) (q : Probe s t) (n : ℕ) :
    (∫ C, obs q C ^ n ∂X.map (move w)) = ∫ C, obs q C ^ n ∂X := by
  have h' := moved_K h w
  by_cases hn : n = 0
  · let _ := h.1
    let _ := h'.1
    simp [hn]
  have hp := Nat.pos_of_ne_zero hn
  simp_rw [power_formula]
  rw [integral_finsetSum _ (fun p _ => mixed_int h' q hp p),
    integral_finsetSum _ (fun p _ => mixed_int h q hp p)]
  apply sum_congr rfl
  intro p _
  obtain ⟨F,hF⟩ := mixed_test q p
  rw [←hF]
  exact (integral_re (full_order h' (slots_pos hp p) F).2).trans
    ((congrArg Complex.re (equal_means h w (slots_pos hp p) F)).trans
      (integral_re (full_order h (slots_pos hp p) F).2).symm)

end Mimics.HalfTest

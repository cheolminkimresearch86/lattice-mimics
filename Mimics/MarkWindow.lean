module

public import Mimics.MarkCut

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {T : Finset Slot} {χ : ℤ → ℝ}


theorem eval_fair (hμ : Fair μ) (l : Slot) :
    MeasurePreserving (fun x : Deck => x l) (μ : Measure Deck) volume := by
  let T : Finset Slot := {l}
  let i : T := ⟨l,mem_singleton_self _⟩
  have h := congrArg (fun ν : ProbabilityMeasure (T → unitInterval) => ν.val) (hμ T)
  change (μ : Measure Deck).map (showMarks T) = Measure.pi (fun _ : T => (volume : Measure unitInterval)) at h
  exact (measurePreserving_eval (fun _ : T => (volume : Measure unitInterval)) i).comp
    (show MeasurePreserving (showMarks T) (μ : Measure Deck) _ from ⟨(show_cont T).measurable,h⟩)

theorem fair_lt (hμ : Fair μ) :
    ∀ᵐ x ∂(μ : Measure Deck), ∀ l, (x l:ℝ) < 1 := by
  have he : ∀ᵐ x : unitInterval ∂volume, (x:ℝ) < 1 := by
    have hn : ∀ᵐ x : unitInterval ∂volume, x ≠ 1 := by simp [ae_iff]
    exact hn.mono fun x hx => lt_of_le_of_ne x.property.2 (fun h => hx (Subtype.ext h))
  exact ae_all_iff.mpr fun i => (eval_fair hμ i).quasiMeasurePreserving.ae he

structure Expanding (u : ℕ → ℤ → ℝ) : Prop where
  prob : ∀ n, ProbCut (u n)
  mono : ∀ i, Monotone (fun n => u n i)
  full : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 1)

def census (Y : Multiset ℤ) : Counts := fun i => Y.count i

theorem bag_count (T : Finset Slot) (i m) (h : ∀ k, (i,k) ∈ T ↔ k < m) :
    census (bag T) i = m := by
  let e : ℕ ↪ Slot := ⟨fun k => (i,k),fun _ _ h => congrArg Prod.snd h⟩
  have he : T.filter (fun l => i = l.1) = (range m).map e := by
    ext ⟨j,k⟩
    simp only [mem_filter,Finset.mem_map,mem_range]
    change ((j,k) ∈ T ∧ i = j) ↔ ∃ a < m, (i,a) = (j,k)
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1,rfl⟩
      exact ⟨k,(h k).mp h1,rfl,rfl⟩
    · rintro ⟨a,ha,rfl,rfl⟩
      exact ⟨(h a).mpr ha,rfl⟩
  rw [census,bag,Multiset.count_map]
  change (T.filter (fun l => i = l.1)).card = m
  rw [he,card_map,card_range]

theorem marks [IsProbabilityMeasure P] (hb : BoundedMeans P) (hμ : Fair μ)
    {u : ℕ → ℤ → ℝ} (hu : Expanding u) :
    ∀ᵐ w ∂ensemble P μ, (∀ n, (keep (u n) w).Finite) ∧
      Monotone (fun n => cut (u n) w) ∧ ∀ S : Finset ℤ,
        ∀ᶠ n in atTop, ∀ i ∈ S, census (output (u n) w) i = w.1 i := by
  have h1 : ∀ᵐ w ∂ensemble P μ, ∀ l, (w.2 l:ℝ) < 1 :=
    Measure.quasiMeasurePreserving_snd.ae (fair_lt hμ)
  filter_upwards [ae_all_iff.mpr (fun n => finite_keep hb hμ (hu.prob n)),h1] with w hw hm
  refine ⟨hw,fun n m h => ?_,fun S => (eventually_all_finset S).mpr fun i _ => ?_⟩
  · intro l hl
    have hc : l ∈ keep (u n) w := (cut_eq _ (hw n)) ▸ (show l ∈ (cut (u n) w:Set Slot) from hl)
    change l ∈ (cut (u m) w:Set Slot)
    rw [cut_eq _ (hw m)]
    exact ⟨hc.1,hc.2.trans (hu.mono _ h)⟩
  · have ht : ∀ᶠ n in atTop, ∀ k ∈ range (w.1 i), (w.2 (i,k):ℝ) < u n i :=
      (eventually_all_finset _).mpr fun k _ => (hu.full i).eventually (lt_mem_nhds (hm (i,k)))
    filter_upwards [ht] with n hn
    apply bag_count
    intro k
    change (i,k) ∈ (cut (u n) w:Set Slot) ↔ _
    rw [cut_eq _ (hw n)]
    exact ⟨And.left,fun h => ⟨h,(hn k (mem_range.mpr h)).le⟩⟩

end Mimics.Pattern

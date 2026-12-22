module

public import Mimics.TwoCenters

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {r : ℕ} {α : Type*}

def restrictPair (l : Fin (r+r) ↪ α) : (Fin r ↪ α) × (Fin r ↪ α) :=
  (⟨fun i => l (i.castAdd r), l.injective.comp (Fin.castAdd_injective _ _)⟩,
   ⟨fun i => l (Fin.natAdd r i), l.injective.comp (Fin.natAdd_injective _ _)⟩)

theorem restrictPair_inj : Function.Injective (restrictPair (r := r) (α := α)) := by
  intro l m h
  ext i
  refine Fin.addCases ?_ ?_ i
  · exact fun j => congrArg (fun p => p.1 j) h
  · exact fun j => congrArg (fun p => p.2 j) h

theorem shared_pair (p : (Fin r ↪ α) × (Fin r ↪ α)) (h : p ∉ Set.range restrictPair) :
    ∃ i j, p.1 i = p.2 j := by
  by_contra! he
  apply h
  have hi : Function.Injective (Fin.append p.1 p.2) := by
    intro i j
    revert i j
    refine Fin.addCases (fun i => Fin.addCases (fun j => ?_) (fun j => ?_))
      (fun i => Fin.addCases (fun j => ?_) (fun j => ?_))
    · simp
    · rw [Fin.append_left,Fin.append_right]; exact fun h => (he i j h).elim
    · rw [Fin.append_left,Fin.append_right]; exact fun h => (he j i h.symm).elim
    · rw [Fin.append_right,Fin.append_right]; simp
  refine ⟨⟨_,hi⟩,Prod.ext ?_ ?_⟩
  · ext i
    exact Fin.append_left _ _ _
  · ext i
    exact Fin.append_right _ _ _

theorem skipped_sum {β : Type*} {ι : Type*} {e : β → ι} (he : Function.Injective e)
    {f : ι → ℂ} (hf : Summable (fun p => ‖f p‖))
    {g : ι → ℝ} (hg : Summable g) (hn : ∀ p, 0 ≤ g p)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ p ∉ Set.range e, d * ‖f p‖ ≤ g p) :
    d * ‖(∑' p, f p) - ∑' l, f (e l)‖ ≤ ∑' p, g p := by
  classical
  let a := (Set.range e).indicator f
  have ha : Summable (fun p => ‖a p‖) := by
    apply Summable.of_nonneg_of_le (fun p => norm_nonneg _) _ hf
    intro p
    simp only [a,Set.indicator]
    split <;> simp
  have hae : ∑' p, a p = ∑' l, f (e l) := by
    rw [← he.tsum_eq (f := a) Set.support_indicator_subset]
    simp [a]
  have hs := hf.of_norm.sub ha.of_norm
  rw [← hae,← hf.of_norm.tsum_sub ha.of_norm]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs.norm) hd).trans ?_
  rw [← tsum_mul_left]
  apply (hs.norm.mul_left d).tsum_le_tsum _ hg
  intro p
  by_cases hp : p ∈ Set.range e
  · simpa [a,hp] using hn p
  · simpa [a,hp] using h p hp

end Mimics.Alignment

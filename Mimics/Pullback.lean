module

public import Mimics.ProjectionTail

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

variable [Fintype ι] {κ : Type} [DecidableEq κ]

def restrictBits (e : ι → κ) (S : Finset κ) := univ.filter (fun i => e i ∈ S)
def extendCost (e : ι → κ) (c : ι → ℝ) (k : κ) :=
  ∑ i : ι, if e i = k then c i else 0

theorem cost_at {e : ι → κ} (he : Function.Injective e) (c : ι → ℝ) (i : ι) :
    extendCost e c (e i) = c i := by
  simp [extendCost,he.eq_iff]

omit [DecidableEq ι] in
theorem cost_off (e : ι → κ) (c : ι → ℝ) (k : κ) (hk : k ∉ Set.range e) :
    extendCost e c k = 0 := by
  exact sum_eq_zero fun i _ => ite_eq_right (fun h => hk ⟨i,h⟩)

theorem cost_sum [Fintype κ] {e : ι → κ} (he : Function.Injective e) (c : ι → ℝ) :
    ∑ k : κ, extendCost e c k ^ 2 = ∑ i, c i ^ 2 := by
  have hs : ∑ k ∈ univ.image e, extendCost e c k ^ 2 = ∑ k, extendCost e c k ^ 2 := by
    refine sum_subset (subset_univ _) (fun k _ hk => ?_)
    rw [cost_off e c k (by simpa [Set.mem_range] using hk)]
    norm_num
  rw [← hs,sum_image he.injOn]
  exact sum_congr rfl fun i _ => by rw [cost_at he]

theorem restrict_insert {e : ι → κ} (he : Function.Injective e) (S : Finset κ) (i : ι) :
    restrictBits e (insert (e i) S) = insert i (restrictBits e S) := by
  ext j
  simp [restrictBits,he.eq_iff]

theorem restrict_osc {e : ι → κ} (he : Function.Injective e)
    {c : ι → ℝ} {f : Weight ι} (hf : Osc c f) :
    Osc (extendCost e c) (fun S => f (restrictBits e S)) := by
  intro S k hk
  dsimp only
  by_cases h : k ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    rw [cost_at he,restrict_insert he]
    exact hf _ _ (by simp [restrictBits,hk])
  · have hs : restrictBits e (insert k S) = restrictBits e S := by
      ext i
      have hne : e i ≠ k := fun heq => h ⟨i,heq⟩
      simp [restrictBits,hne]
    rw [hs,cost_off _ _ _ h,sub_self,abs_zero]

end Mimics.Cover

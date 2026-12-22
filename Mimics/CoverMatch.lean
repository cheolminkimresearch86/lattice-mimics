module

public import Mimics.SwapJoint
public import Mimics.NestedJoint
public import Mimics.AllPairs

@[expose] public section
noncomputable section
namespace Mimics.Transport
open Finset
open Mimics.Cover Mimics.Thin Mimics.Stable
open scoped Matrix

theorem projected_swap {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {V : Matrix ι κ ℂ} (hv : Vᴴ * V = 1)
    {r : ℕ} (hr : r ≤ Fintype.card κ) {i : ι}
    (h : Varies (subsample (FiniteLaw.weight V) r) (layer ι r) i) :
    let w := subsample (FiniteLaw.weight V) r
    ∃ π : Finset ι → Finset ι → ℝ, (∀ x y, 0 ≤ π x y) ∧
      (∀ x, ∑ y, π x y = conditional w (yes (layer ι r) i) x) ∧
      (∀ y, ∑ x, π x y = conditional w (no (layer ι r) i) y) ∧
      (∀ x y, 0 < π x y → x ∈ yes (layer ι r) i ∧ y ∈ no (layer ι r) i ∧
        ∃ j ∉ x, insert j (x.erase i) = y) :=
  swap_coupling (r := r) (fixed_subsample (fixed_projection hv) hr).nn
    (regular_pairs _) (subsample_pairs (fixed_projection hv) hr (upper_projection hv))
    (fun _ hx => (mem_filter.mp hx).2) h

end Mimics.Transport

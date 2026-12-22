module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology

@[expose] public section
noncomputable section
namespace Mimics.Transport
open Finset
variable {α : Type} [Fintype α] [Preorder α]

structure Joint (p q : α → ℝ) (w : α → α → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ w i j
  row : ∀ i, ∑ j, w i j = p i
  col : ∀ j, ∑ i, w i j = q j
  support : ∀ i j, ¬ i ≤ j → w i j = 0

def reachable (p : α → ℝ) := {q | ∃ w, Joint p q w}

theorem convex_reachable (p : α → ℝ) : Convex ℝ (reachable p) := by
  rintro x ⟨w,h⟩ y ⟨v,g⟩ a b ha hb hab
  refine ⟨fun i j => a*w i j + b*v i j,fun i j =>
    add_nonneg (mul_nonneg ha (h.nn i j)) (mul_nonneg hb (g.nn i j)),?_,?_,?_⟩
  · intro i
    rw [sum_add_distrib,← mul_sum,← mul_sum,h.row,g.row,← add_mul,hab,one_mul]
  · intro j
    rw [sum_add_distrib,← mul_sum,← mul_sum,h.col,g.col]
    rfl
  · intro i j hj
    simp [h.support i j hj,g.support i j hj]

variable [DecidableEq α]

def push (p : α → ℝ) (r : α → α) : α → ℝ := ∑ i,p i • Pi.single (r i) (1:ℝ)

omit [Preorder α] in
theorem push_id (p : α → ℝ) : push p id = p := by
  ext i
  simp [push,Pi.single_apply]

theorem push_mem {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) (r : α → α) (hr : ∀ i, i ≤ r i) :
    push p r ∈ reachable p := by
  refine ⟨fun i j => if j = r i then p i else 0,?_,?_,?_,?_⟩
  · intro i j
    split <;> simp [hp]
  · intro i
    simp
  · intro j
    simp [push,Pi.single_apply]
  · intro i j hn
    have he : j ≠ r i := fun h => hn (h.symm ▸ hr i)
    simp [he]

omit [DecidableEq α] in
theorem pick (f : α → ℝ) :
    ∃ r : α → α, (∀ i, i ≤ r i) ∧ Monotone (f ∘ r) ∧ ∀ i, f (r i) ≤ f i := by
  classical
  have h (i : α) : ∃ j, i ≤ j ∧ ∀ k, i ≤ k → f j ≤ f k := by
    obtain ⟨j,hj,hk⟩ := exists_min_image (univ.filter (i ≤ ·)) f
      ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
    exact ⟨j,(mem_filter.mp hj).2,fun k h => hk _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  choose r hr hm using h
  exact ⟨r,hr,fun i j hij => hm i _ (hij.trans (hr j)),fun i => hm i i le_rfl⟩

omit [DecidableEq α] in
theorem coupling {p q : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : ∀ f : α → ℝ, Monotone f → (∑ i,p i*f i) ≤ ∑ i,q i*f i) :
    ∃ w, Joint p q w := by
  classical
  let S := push p '' {r : α → α | ∀ i, i ≤ r i}
  have hc : convexHull ℝ S ⊆ reachable p := by
    refine convexHull_min ?_ (convex_reachable p)
    rintro _ ⟨r,hr,rfl⟩
    exact push_mem hp r hr
  apply hc
  by_contra hn
  obtain ⟨F,u,hq',hs⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ S)
    ((Set.toFinite S).isCompact_convexHull ℝ).isClosed hn
  let f (i : α) := F (Pi.single i (1:ℝ))
  obtain ⟨r,hr,hm,hl⟩ := pick f
  have hf (x : α → ℝ) (g : α → α) : F (push x g) = ∑ i,x i * f (g i) := by
    simp [push,map_sum,f]
  have ht : F (push p r) ≤ F q := by
    rw [hf,← push_id q,hf]
    exact (h _ hm).trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (hq i))
  exact not_lt.mpr ht (hq'.trans (hs _ (subset_convexHull ℝ S ⟨r,hr,rfl⟩)))

end Mimics.Transport

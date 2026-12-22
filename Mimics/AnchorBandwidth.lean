module

public import Mimics.AnchorEdge

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open Sampling
variable {r : ℕ} {T : Finset ℤ} {a : ℝ}
def fee (a : ℝ) (k : Fin r) (p : Node r T) := if p = Sum.inl k then a/2 else 0
def tax (a : ℝ) : Node r T → ℝ := Sum.elim (fun _ => 0) (fun _ => a/2)
def allowance (a : ℝ) (p q : Node r T) : Set (Coordinates r) :=
  {ξ | (∀ k, |ξ k| ≤ fee a k p + fee a k q) ∧ |∑ k, ξ k| ≤ tax a p + tax a q}

theorem impulse_cost (p : Node r T) {d : ℝ} (hd : |d| ≤ a/2) (k : Fin r) :
    |impulse d p k| ≤ fee a k p := by
  cases p with
  | inl j =>
    by_cases hj : j = k
    · simpa [impulse,fee,hj] using hd
    · simp [impulse,fee,hj,Ne.symm hj]
  | inr j => simp [impulse,fee]

theorem impulse_net (p : Node r T) {d : ℝ} (hd : |d| ≤ a/2) :
    |(∑ k, impulse d p k) - d| ≤ tax a p := by
  cases p <;> simp [impulse,tax,hd]

theorem allowed (ha : 0 < a) (p q : Node r T) (t : ℝ) (ht : |t| ≤ 1/2) :
    impulse (t*a) q - impulse (t*a) p ∈ allowance a p q := by
  have hd : |t*a| ≤ a/2 := by
    rw [abs_mul,abs_of_pos ha]
    linarith [mul_le_mul_of_nonneg_right ht ha.le]
  constructor
  · intro k
    rw [Pi.sub_apply,abs_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (impulse_cost p hd k) (impulse_cost q hd k))
  · simp only [Pi.sub_apply,sum_sub_distrib]
    rw [abs_sub_comm,←sub_sub_sub_cancel_right _ _ (t*a)]
    exact (abs_sub _ _).trans (add_le_add (impulse_net p hd) (impulse_net q hd))

def band (r : ℕ) (a : ℝ) := {ξ : Coordinates r | (∀ i, |ξ i| ≤ a) ∧ |∑ i, ξ i| ≤ 3}

theorem charges {W : Node r T → ℝ} (σ : Equiv.Perm (Node r T))
    (x : Node r T → ℝ) (hb : ∀ i, |x i| ≤ W i + W (σ i)) :
    |∑ i, x i| ≤ (∑ i, W i) + ∑ i, W i := by
  have ht := (abs_sum_le_sum_abs x univ).trans (sum_le_sum (s:=univ) (fun i _ => hb i))
  rwa [sum_add_distrib,Equiv.sum_comp σ W] at ht

theorem permutation_cost (ha : a ∈ Set.Ioo (0:ℝ) 1) (hT : T.card ≤ 3)
    (σ : Equiv.Perm (Node r T)) (v : Node r T → Coordinates r)
    (hv : ∀ i ∈ univ, v i ∈ allowance a i (σ i)) : (∑ i, v i) ∈ band r a := by
  constructor
  · intro k
    simp only [Finset.sum_apply]
    have hb := charges (W:=fee a k) σ (fun i => v i k) (fun i => (hv i (mem_univ _)).1 k)
    simp only [fee,sum_ite_eq',mem_univ,↓reduceIte] at hb
    linarith
  · simp only [Finset.sum_apply]
    rw [sum_comm]
    have hb := charges (W:=tax a) σ (fun i => ∑ k, v i k) (fun i => (hv i (mem_univ _)).2)
    refine hb.trans ?_
    simp [tax,Node,Fintype.sum_sum_type]
    have htn : (T.card:ℝ) ≤ 3 := by exact_mod_cast hT
    nlinarith [ha.2,Nat.cast_nonneg (α:=ℝ) T.card]

def minorAt (a : ℝ) (T : Finset ℤ) (z : Sites r) :=
  (Arc.block a (atNode (T:=T) z)).det

theorem carrier_minor (ha : a ∈ Set.Ioo (0:ℝ) 1) (hT : T.card ≤ 3) :
    carried (band r a) (fun z => minorAt a T z) := by
  simp only [minorAt,Matrix.det_apply',Arc.block,Matrix.of_apply]
  refine carrier_sum univ (fun (σ : Equiv.Perm (Node r T)) z => (((Equiv.Perm.sign σ:ℤ):ℝ) * ∏ i, Kernel a (atNode z (σ i)) (atNode z i))) ?_
  intro σ _
  simp only [Binary.kernel_symm a (atNode _ (σ _))]
  apply carrier_scale
  apply carrier_prod _ (fun i z => Kernel a (atNode z i) (atNode z (σ i)))
    (fun i => allowance a i (σ i)) _ (permutation_cost ha hT σ)
  intro i _
  exact carrier_scale (carrier_edge i (σ i) a (allowed ha.1 i (σ i))) a

end Mimics.Coupling

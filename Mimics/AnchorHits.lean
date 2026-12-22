module

public import Mimics.AnchorEdge
public import Mimics.DiagonalSinc

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open Work2 Sampling
variable {r : ℕ}

def hit (i : ℤ) (z : Sites r) : ℝ := ∑ k, sineKernel ((z k:ℝ)-i)

theorem hit_value (i : ℤ) {z : Sites r} (hz : Function.Injective z) :
    hit i z = if i ∈ Set.range z then 1 else 0 := by
  simp only [hit,←Int.cast_sub,sineKernel_int,sub_eq_zero]
  by_cases hi : i ∈ Set.range z
  · rw [ite_eq_left hi]
    obtain ⟨k,rfl⟩ := hi
    simp [hz.eq_iff]
  · rw [ite_eq_right hi]
    exact sum_eq_zero fun k _ => ite_eq_right (fun he => hi ⟨k,he⟩)

def singletonBand (r : ℕ) := {ξ : Coordinates r | ∃ k, ∀ j, |ξ j| ≤ if j = k then 1/2 else 0}

theorem carrier_hit (i : ℤ) : carried (singletonBand r) (hit i) := by
  unfold hit
  apply carrier_sum
  intro k _
  let p : Node r {i} := Sum.inl k
  let q : Node r {i} := Sum.inr ⟨i,mem_singleton_self i⟩
  have he (t : ℝ) (ht : |t| ≤ 1/2) :
      impulse (t*1) q - impulse (t*1) p ∈ singletonBand r := by
    refine ⟨k,fun j => ?_⟩
    by_cases h : j = k <;> simp [p,q,impulse,h]
    simpa using ht
  simpa only [one_mul] using! carrier_edge p q 1 he

def sparse (r : ℕ) := {ξ : Coordinates r | ∃ E : Finset (Fin r), E.card ≤ 3 ∧
  (∀ i, i ∉ E → ξ i = 0) ∧ ∑ i, |ξ i| ≤ 3/2}

theorem carrier_hits [Nonempty (Fin r)] {U : Finset ℤ} (hu : U.card ≤ 3) :
    carried (sparse r) (fun z => ∏ i ∈ U, hit i z) := by
  apply carrier_prod U hit (fun _ => singletonBand r) (fun i _ => carrier_hit i)
  intro v hv
  choose! k hk using hv
  refine ⟨U.image k,card_image_le.trans hu,?_,?_⟩
  · intro j hj
    simp only [Finset.sum_apply]
    apply sum_eq_zero
    intro i hi
    have hne : j ≠ k i := fun h => hj (mem_image.mpr ⟨i,hi,h.symm⟩)
    exact abs_nonpos_iff.mp (by simpa [hne] using hk i hi j)
  · simp only [Finset.sum_apply]
    refine (sum_le_sum (fun j _ => abs_sum_le_sum_abs (fun i => v i j) U)).trans ?_
    rw [sum_comm]
    refine (sum_le_sum (fun i hi => sum_le_sum (s:=univ) (fun j _ => hk i hi j))).trans ?_
    have hn : (U.card:ℝ) ≤ 3 := by exact_mod_cast hu
    simp
    linarith

end Mimics.Coupling

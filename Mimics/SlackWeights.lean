module

public import Mimics.ArcCounts
public import Mimics.ScalarTransfer

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar


variable {M : ℕ}

def evens (M : ℕ) := univ.filter fun j : Fin M => j.val % 2 = 0

theorem even_mem (i : Fin M) : i ∈ evens M ↔ i.val%2 = 0 := by simp [evens]

theorem even_nonempty (h : 0 < M) : (evens M).Nonempty := by
  exact ⟨⟨0,h⟩, (even_mem _).mpr rfl⟩

theorem constant_circuit (l : List Bool) (h : ∀ x ∈ l, x = false) : circuit l = 0 := by
  cases l with
  | nil => rfl
  | cons x l =>
    have hx := h x List.mem_cons_self
    have hl : ∀ y ∈ l, y = false := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [circuit,hx]
    clear h hx
    induction l with
    | nil => rfl
    | cons y w ih =>
      have hy := hl y List.mem_cons_self
      rw [steps_cons,hy,ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
      rfl

theorem even_count (M : ℕ) : oddCount (evens M) = 0 := by
  rw [oddCount,← arc_turn]
  apply constant_circuit
  intro x hx
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hn,ht⟩ := List.mem_filter.mp hn
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hn
  rw [zero_add] at ht ⊢
  rw [hit_lt _ (List.mem_range.mp hj),decide_eq_true_eq,even_mem] at ht
  have hh : j%2 = 0 := ht
  simp [color,Nat.odd_iff,hh]

def others (i : Fin M) := univ.filter fun j => j ∉ evens M ∧ j ≠ i

theorem other_mem (i j : Fin M) : j ∈ others i ↔ j ∉ evens M ∧ j ≠ i := by
  simp [others]

theorem other_exists (hm : 4 ≤ M) (i : Fin M) : (others i).Nonempty := by
  by_cases h : i.val = 1
  · refine ⟨⟨3,by omega⟩, (other_mem _ _).mpr ⟨?_,?_⟩⟩
    · simp [even_mem]
    · exact fun he => by have : 3 = i.val := congrArg Fin.val he; omega
  · refine ⟨⟨1,by omega⟩, (other_mem _ _).mpr ⟨?_,?_⟩⟩
    · simp [even_mem]
    · exact fun he => h (congrArg Fin.val he.symm)

def spike (i : Fin M) (ε : ℝ) (j : Fin M) :=
  (if j = i then 1-ε else 0) + (if j ∈ others i then ε / (others i).card else 0)

theorem spike_here (i : Fin M) (ε : ℝ) : spike i ε i = 1-ε := by simp [spike,other_mem]

theorem spike_sum (hm : 4 ≤ M) (i : Fin M) (ε : ℝ) : ∑ j, spike i ε j = 1 := by
  have hp : 0 < ((others i).card:ℝ) := by exact_mod_cast card_pos.mpr (other_exists hm i)
  unfold spike
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ i),← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hp.ne']
  ring

theorem spike_support (hm : 4 ≤ M) {i : Fin M} (hi : i ∉ evens M)
    {ε : ℝ} (he : 0 < ε) (hu : ε < 1) : OnComplement (evens M) (spike i ε) := by
  constructor
  · intro j hj
    have hn : j ≠ i := fun e => hi (e ▸ hj)
    simp [spike,other_mem,hj,hn]
  · intro j hj
    by_cases h : j = i
    · rw [h,spike_here]
      linarith
    · have hp : 0 < ((others i).card:ℝ) := by exact_mod_cast card_pos.mpr (other_exists hm i)
      simpa [spike,other_mem,hj,h] using div_pos he hp

end Mimics.Scalar

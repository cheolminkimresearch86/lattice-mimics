module

public import Mimics.Eligible

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Work2.Model Filter Topology
open scoped ENNReal
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {ν : Measure ℝ} {J : Measure Joint}
open Pattern
variable {N n m D K j l k : ℕ} {S : Finset ℤ} {H ρ c C : ℝ}

open Scalar
variable {L i r : ℕ} {U : Finset (Fin (L+1))}

/-- One auxiliary occupied vertex after the last guard. It contributes no root. -/
def augmented (n K : ℕ) (S : Finset ℤ) :=
  insert (Fin.last (Cuts.len (n+K))) (strip (n+K) (Cuts.len (n+K)+1) S)

theorem end_hit (n K : ℕ) (S : Finset ℤ) :
    Scalar.hit (augmented n K S) (Cuts.len (n+K)) = true :=
  (hit_fin _ (Fin.last _)).mpr (mem_insert_self _ _)

theorem aug_iff (hj : j < Cuts.len (n+K)) :
    Scalar.hit (augmented n K S) j = true ↔ (j:ℤ)-(n+K:ℕ) ∈ S := by
  rw [hit_lt _ (by omega),decide_eq_true_eq]
  have h : (⟨j,by omega⟩ : Fin (Cuts.len (n+K)+1)) ≠ Fin.last _ :=
    fun he => hj.ne (congrArg Fin.val he)
  simp [augmented,strip,h]

theorem aug_position (hs : S ⊆ win n) (hj : j < Cuts.len (n+K))
    (hh : Scalar.hit (augmented n K S) j = true) : K ≤ j ∧ j < K+Cuts.len n := by
  have h := mem_win.mp (hs ((aug_iff hj).mp hh))
  unfold Cuts.len;omega

theorem aug_edge (hs : S ⊆ win n) (hK : 2 ≤ K) (hj : j < 2) :
    Scalar.hit (augmented n K S) j = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  have := aug_position hs (K:=K) (j:=j) (by unfold Cuts.len;omega) he
  omega

theorem same_core (n K : ℕ) (S : Finset ℤ) (hj : j < Cuts.len n) :
    Scalar.hit (augmented n K S) (K+j) = Scalar.hit (strip n (Cuts.len n) S) j := by
  apply Bool.eq_iff_iff.mpr
  rw [aug_iff (by unfold Cuts.len at *;omega),hit_lt _ hj,decide_eq_true_eq]
  rw [show ((K+j:ℕ):ℤ)-(n+K:ℕ) = (j:ℤ)-n by omega]
  simp [strip]

def lead (U : Finset (Fin (L+1))) : ℕ :=
  if h : U.Nonempty then (U.min' h).val else L

theorem lead_spec (he : Scalar.hit U L = true) :
    Scalar.hit U (lead U) = true ∧ lead U ≤ L ∧
    ∀ j ≤ L, Scalar.hit U j = true → lead U ≤ j := by
  have hu : U.Nonempty := ⟨Fin.last _,(hit_fin _ (Fin.last L)).mp he⟩
  unfold lead
  rw [dite_eq_left hu]
  refine ⟨(hit_fin _ _).mpr (min'_mem _ _),Nat.le_of_lt_succ (U.min' hu).isLt,?_⟩
  intro j hj ht
  exact min'_le U ⟨j,by omega⟩ ((hit_fin _ ⟨j,by omega⟩).mp ht)

theorem lead_bounds (hs : S ⊆ win n) (ht : S.Nonempty) :
    K ≤ lead (augmented n K S) ∧ lead (augmented n K S) < K+Cuts.len n := by
  obtain ⟨i,hi⟩ := ht
  have hw := mem_win.mp (hs hi)
  let k := (i+(n+K:ℕ)).toNat
  have hk : k < Cuts.len (n+K) := by unfold k Cuts.len;omega
  have h : Scalar.hit (augmented n K S) k = true :=
    (aug_iff hk).mpr (by rwa [show (k:ℤ)-(n+K:ℕ) = i by unfold k;omega])
  obtain ⟨hl,_,hm⟩ := lead_spec (end_hit n K S)
  exact aug_position hs ((hm k hk.le h).trans_lt hk) hl

/-- Relocate only the leading double to the outermost left guard. -/
def inner (U : Finset (Fin (L+1))) (i : ℕ) : ℕ :=
  if i = 0 then 1 + extra U (lead U)
  else if i+1 = lead U then 1 else mult U i

theorem inner_move (he : Scalar.hit U L = true) (hl : 2 ≤ lead U) (i : ℕ) :
    inner U i + (if i = lead U - 1 then extra U (lead U) else 0) =
      mult U i + (if i = 0 then extra U (lead U) else 0) := by
  obtain ⟨_,hu,hm⟩ := lead_spec he
  have hh (j) (hj : j < lead U) : Scalar.hit U j = false :=
    Bool.eq_false_iff.mpr fun h => hj.not_ge (hm _ (by omega) h)
  by_cases h : i = 0
  · subst i
    simp [inner,mult,hh 0 (by omega),show 0 ≠ lead U-1 by omega,extra,hh 1 (by omega)]
  · by_cases h' : i+1 = lead U
    · rw [inner,ite_eq_right h,ite_eq_left h',ite_eq_left (show i = lead U-1 by omega),
        ite_eq_right h,mult,ite_eq_right (by rw [hh i (by omega)];decide),h',add_zero]
    · simp [inner,h,h',show i ≠ lead U-1 by omega]

end Mimics.Endpoint

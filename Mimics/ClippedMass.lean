module

public import Mimics.CommonAtoms

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Work2.Model Filter Topology
open scoped ENNReal
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {ν : Measure ℝ} {J : Measure Joint}
open Pattern
variable {μ : ProbabilityMeasure Deck} {N n m k : ℕ} {I S T : Finset ℤ} {D : Finset Slot}
variable {v : ℕ → ℤ → ℝ} {χ : ℤ → ℝ} {A : ℕ → Finset (Finset ℤ)}

open scoped NNReal
variable {r : ℝ} {b : ℕ → Finset ℤ → ℝ}

abbrev Traces := ℕ → Finset ℤ → ℤ → ℝ
variable {F : Traces}

def Tests (a B : ℝ) (N : ℕ) (A : ℕ → Finset (Finset ℤ)) (F : Traces) : Prop :=
  ∀ n ∈ Icc N (2*N), ∀ S ∈ A n, S.Nonempty ∧ WindowTest a 0 B N (win n) S (F n S)

def Separates (a B : ℝ) (P : Measure Counts) : Prop :=
  ∃ p : ℝ, 0 < p ∧ ∀ᶠ N in atTop, ∃ A F,
    p ≤ P.real (rawUnion A N) ∧ Tests a B N A F

def fee (P : Measure Counts) (μ : ProbabilityMeasure Deck) (v : ℕ → ℤ → ℝ) (F : Traces)
    (n : ℕ) (S : Finset ℤ) :=
  errorMass (retained P μ (v n)) S (compensate (v n) (F n S))

def clipped (P : Measure Counts) (μ : ProbabilityMeasure Deck) (v : ℕ → ℤ → ℝ)
    (A : ℕ → Finset (Finset ℤ)) (F : Traces) (N n : ℕ) (S : Finset ℤ) :=
  weight v A N n S * max ((retained P μ (v n)).real {S.val} - fee P μ v F n S) 0

theorem clipped_nn (hv : Expanding v) :
    0 ≤ clipped P μ v A F N n S :=
  mul_nonneg (weight_bounds hv _ _ _ _).1 (le_max_right _ _)

theorem meshes (hN : 2 ≤ N) (hn : n ∈ Icc N (2*N)) :
    (∀ j ∈ win n, |(j:ℝ)| ≤ 2*N) ∧ ((win n).card:ℝ) ≤ 5*N := by
  have hh := mem_Icc.mp hn
  constructor
  · intro j hj
    rw [abs_le]
    rw [mem_win] at hj
    have ht : -(2*(N:ℤ)) ≤ j ∧ j ≤ 2*(N:ℤ) := by omega
    exact_mod_cast ht
  · rw [card_win]
    exact_mod_cast (show 2*n+1 ≤ 5*N by omega)

theorem clipped_le [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Mask a B) (hN : 2 ≤ N) (hB : 0 < B) (hp : Mimic B (fixed ha 0 P))
    (hq : Mimic B (fixed ha 0 Q)) (hμ : Fair μ) (ht : Tests a B N A F)
    (hn : n ∈ Icc N (2*N)) (hs : S ∈ A n) :
    clipped P μ K.profile A F N n S ≤ (ensemble Q μ).real (first K.profile A N n S) := by
  have hv := K.valid ha
  rw [first_weight (means hB hq) hμ hv,clipped]
  apply mul_le_mul_of_nonneg_left _ (weight_bounds hv _ _ _ _).1
  apply max_le _ measureReal_nonneg
  exact (compare_one (by exact_mod_cast (show 1 ≤ N by omega)) (meshes hN hn).1 hB hp hq
    hμ (hv.prob n) (K.trace 0 n) (ht n hn S hs).2).2

theorem recover_fee (hv : Expanding v) (hμ : Fair μ) (hb : BoundedMeans P)
    (ht : Tests a B N A F) (hn : n ∈ Icc N (2*N)) (hs : S ∈ A n) :
    (ensemble P μ).real (first v A N n S) - fee P μ v F n S ≤ clipped P μ v A F N n S := by
  have we := weight_bounds hv A N n S
  have hn' : 0 ≤ fee P μ v F n S := integral_nonneg
    (loss_nn (fun i => div_nonneg ((ht n hn S hs).2.nn i) ((hv.prob n).pos i).le) S)
  rw [first_weight hb hμ hv,clipped]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) we.1)
  rw [mul_sub]
  exact sub_le_sub_left (mul_le_of_le_one_left hn' we.2) _

theorem all_fees [IsProbabilityMeasure P] (K : Mask a B) (hN : 2 ≤ N) (hB : 0 < B)
    (hp : Mimic B (fixed ha 0 P)) (hs : ∀ᵐ X ∂P, ∀ j, X j ≤ 1)
    (hμ : Fair μ) (ht : Tests a B N A F) :
    ∑ n ∈ Icc N (2*N), ∑ S ∈ A n, fee P μ K.profile F n S ≤ 5400/(N:ℝ)^16 := by
  have h0 : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hx : 0 < (N:ℝ) := by linarith
  calc
    _ ≤ ∑ _n ∈ Icc N (2*N), (2700:ℝ)/(N:ℝ)^17 := by
      apply sum_le_sum
      intro n hn
      exact lemma_6_4 (u:=F n) h0 (meshes hN hn).1 (meshes hN hn).2 hB hp hs hμ
        ((K.valid ha).prob n) (K.trace 0 n) (fun S h => (ht n hn S h).2)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show 2*N+1-N = N+1 by omega,Nat.cast_succ]
      field_simp
      linarith

end Mimics.Endpoint

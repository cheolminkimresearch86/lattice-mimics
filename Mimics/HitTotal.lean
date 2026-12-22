module

public import Mimics.HitMass
public import Mimics.LocalRule

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}


variable {V : (Fin t → Fin M) → Fin M → ℝ}

theorem pair_identity (x : Fin t → Fin M) (y : Fin s → Fin M) :
    joint V x y * pairs (Fin.append x y) =
      2 * ∑ j ∈ sitesOf x, if j ∈ sitesOf y then joint V x y else 0 := by
  by_cases h : joint V x y = 0
  · simp [h]
  obtain ⟨hx,hy⟩ := joint_simple x y h
  rw [pair_formula _ _ hx hy,← sum_filter,← sum_filter,
    show (sitesOf y).filter (· ∈ sitesOf x) = (sitesOf x).filter (· ∈ sitesOf y) by
      ext; simp [and_comm],sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  ring

theorem hit_total (hv : ∀ x, Rule H s x (V x)) :
    meanPairs s V = 2 * ∑ x, ∑ j ∈ sitesOf x, V x j * influence s x j := by
  rw [meanPairs,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [pair_identity]
  rw [← mul_sum,sum_comm]
  simp_rw [← sum_filter,hit_formula (hv x)]

def energy (s : ℕ) (Y : (Fin t → Fin M) → Finset (Fin M))
    (Λ : (Fin t → Fin M) → Fin M → ℝ) :=
  ∑ x, ∑ j ∈ Y x, Λ x j * influence s x j

theorem hit_lower (hv : ∀ x, Rule H s x (V x))
    {Y : (Fin t → Fin M) → Finset (Fin M)}
    {Λ : (Fin t → Fin M) → Fin M → ℝ} {ε : ℝ}
    (hy : ∀ x, Y x ⊆ sitesOf x) (hl : ∀ x, ∀ j ∈ Y x, ε * Λ x j ≤ V x j) :
    2 * ε * energy s Y Λ ≤ meanPairs s V := by
  rw [hit_total hv,mul_assoc,energy]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ Y x, V x j * influence s x j := by
      refine sum_le_sum fun j hj => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hl x _ hj) (influence_nn ..)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (hy x) fun j _ _ =>
      mul_nonneg ((hv x).nn j) (influence_nn ..)

def eligible (t s : ℕ) (β A : ℝ) (x : Fin t → Fin M) :=
  centers (t+s) t β A (sitesOf x)

theorem common_rule {C c γ β A : ℝ}
    (he : M%2=0) (hg : 0 < γ) (hC : 0 ≤ C) (hc : 0 < c)
    (h : ((H+s-1:ℕ):ℝ) < (M:ℝ)/2 - β * M/2 - 5*γ*M)
    (Λ : (Fin t → Fin M) → Fin M → ℝ) (hΛ : ∀ x y, 0 ≤ Λ x y)
    (hd : ∀ x, Function.Injective x →
      Distort (sitesOf x) (eligible t s β A x) (base x) (Λ x) C c) :
    ∃ V : (Fin t → Fin M) → Fin M → ℝ,
      (∀ x, Rule H s x (V x)) ∧
      2*amount C c γ * energy s (eligible t s β A) Λ ≤ meanPairs s V := by
  classical
  let W (x : Fin t → Fin M) :=
    modified C c γ (sitesOf x) (eligible t s β A x) (base x) (Λ x)
  let F (x : Fin t → Fin M) := if Function.Injective x then W x else base x
  have hv (x : Fin t → Fin M) : Rule H s x (F x) := by
    unfold F
    split
    next hx => exact (center_rule he hg hC hc h x _ (hΛ x) (hd x hx)).1
    next => exact unchanged H s x
  let Y (x : Fin t → Fin M) := if Function.Injective x then eligible t s β A x else ∅
  have hy (x : Fin t → Fin M) : Y x ⊆ sitesOf x := by
    unfold Y
    split
    · exact fun j hj => ((center_iff ..).mp hj).1
    · exact empty_subset _
  have hu (x : Fin t → Fin M) (j : Fin M) (hj : j ∈ Y x) : amount C c γ * Λ x j ≤ F x j := by
    by_cases hx : Function.Injective x
    · simp only [Y,F,ite_eq_left hx] at *
      exact (center_rule he hg hC hc h x _ (hΛ x) (hd x hx)).2.2 j hj
    · simp [Y,hx] at hj
  have hh : energy s (eligible t s β A) Λ = energy s Y Λ := by
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : Function.Injective x
    · simp [Y,hx]
    · have hz := not_ne_iff.mp (mt (alt_ne x).mp hx)
      simp [influence,front,hz]
  exact ⟨F,hv,by rw [hh];exact hit_lower hv hy hu⟩

end Mimics.Quad

module

public import Mimics.LiftSpectrum

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}

open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}

variable {F : SchwartzMap (Coordinates r) ℂ} {b : ℝ}

def cycleTest (ha : 0 < a) (hm : 0 < M) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ)
    (w : (Fin L → Fin M) → ℝ) :=
  ∑ p : Marked M L, (share w p:ℂ) * ∑ f : Fin r ↪ Fin L, perClass ha hm θ F p.2 (p.1 ∘ f)

def seriesTest (a θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ) (D : Sites r → ℝ) :=
  ∑' u : Sites r, (D u:ℂ) * F (Sampling.loc a θ u)

theorem series_cycle (ha : 0 < a) (hm : 0 < M) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ)
    (w : (Fin L → Fin M) → ℝ) :
    seriesTest a θ F (gridCoeff hm w) = cycleTest ha hm θ F w := by
  have h := hasSum_sum (s:=univ) (fun (p : Marked M L) _ =>
    (select_sum ha hm θ F p.2 p.1).mul_left (share w p:ℂ))
  unfold seriesTest
  simp only [gridCoeff,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,sum_mul,mul_assoc]
  exact h.tsum_eq

theorem modal_class (ha : 0 < a) (hm : 0 < M) (θ : ℝ) (j : Fin M) (d : Sites r → ℂ)
    (hd : ∀ q, perClass ha hm θ F j q = ∑ k ∈ boxModes r H, d k * test k q)
    (w : (Fin L → Fin M) → ℝ) :
    (∑ z, (share w (z,j):ℂ) * ∑ f : Fin r ↪ Fin L, perClass ha hm θ F j (z ∘ f)) =
      ∑ k ∈ boxModes r H, (d k / M) * ∑ z, (w z:ℂ) * factorialTest k z := by
  have he (z : Fin L → Fin M) :
      (share w (z,j):ℂ) * ∑ f : Fin r ↪ Fin L, perClass ha hm θ F j (z ∘ f) =
      ∑ k ∈ boxModes r H, (d k / M) * ((w z:ℂ) * factorialTest k z) := by
    simp_rw [hd]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [←mul_sum,factorialTest,share,Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm

theorem lift_match (ha : 0 < a) (θ : ℝ) (hf : Box b F)
    (hB : 0 < B) (h : StrongCircle M L (band B L) c w) (hb : a*M*b ≤ B*L) :
    seriesTest a θ F (gridCoeff h.grid w) =
      seriesTest a θ F (gridCoeff h.grid (original M L)) := by
  rw [series_cycle ha,series_cycle ha,cycleTest,cycleTest,
    Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨d,hd⟩ := class_expansion ha h.grid θ hf hB h.count hb j
  rw [modal_class ha h.grid θ j d hd,modal_class ha h.grid θ j d hd]
  exact sum_congr rfl fun k hk => congrArg (_ * ·) (h.tests r k ((boxModes_iff k).mp hk))

end Mimics.Quad

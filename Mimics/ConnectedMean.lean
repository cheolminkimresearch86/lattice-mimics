module

public import Mimics.SharedMean
public import Mimics.ConnectedKernel

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
variable {r : ℕ}

def prodRef (F : SchwartzMap (Coordinates r) ℂ) (t u : ℝ) (z : Coordinates (r+r)) :=
  joint F t u z * ((sineDensity (front z)*sineDensity (back z):ℝ):ℂ)

theorem product_mean (F : SchwartzMap (Coordinates r) ℂ) (t u : ℝ) :
    Integrable (prodRef F t u) ∧
    (∫ z, prodRef F t u z) = refMean F * conj (refMean F) := by
  let f (s : ℝ) (x : Coordinates r) := translated F (fun _ => s) x * (sineDensity x:ℂ)
  have hi (s : ℝ) : Integrable (f s) := reference_integrable _
  have he (s : ℝ) : (∫ x, f s x) = refMean F := reference_translate F s
  have hh : prodRef F t u = fun z => f t (front z) * conj (f u (back z)) := by
    funext z
    unfold prodRef joint f
    rw [Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
    change _ = F (shift (front z) t) * _ * (conj (F (shift (back z) u)) * _)
    ring
  rw [hh]
  have hj : Integrable (fun x => conj (f u x)) := Complex.conjCLE.toContinuousLinearMap.integrable_comp (hi u)
  refine ⟨integrable_split (hi t) hj,?_⟩
  rw [integral_split (f t) (fun y => conj (f u y)),integral_conj,he,he]

def refCost (F : SchwartzMap (Coordinates r) ℂ) :=
  (((r+r).factorial:ℝ) * (4 * cost F^2)) * (∫ x, @radial r x)^2

theorem connected_mean (hr : 0 < r) (F : SchwartzMap (Coordinates r) ℂ) (t u : ℝ) :
    (1+|t-u|)^2 * ‖refMean (jointTest F t u) - refMean F * conj (refMean F)‖ ≤ refCost F := by
  let w (s : ℝ) (x : Coordinates r) := radial (shift x s)
  have hw (s) : Integrable (w s) :=
    (measurePreserving_add_right (volume : Measure (Coordinates r)) (fun _ => s)).integrable_comp_of_integrable
      (radial_integrable hr)
  have he (s) : (∫ x, w s x) = ∫ x, @radial r x := integral_add_right_eq_self (μ := volume) (@radial r) (fun _ => s)
  obtain ⟨hp,hs⟩ := product_mean F t u
  rw [← hs,refMean,← integral_sub (reference_integrable _) hp]
  refine (scale_norm ((integrable_split (hw t) (hw u)).const_mul
    (((r+r).factorial:ℝ) * (4 * cost F^2))) (sq_nonneg _)
    (ae_of_all _ (connected_bound hr F t u))).trans_eq ?_
  rw [integral_const_mul,integral_split (w t) (w u),he,he,refCost,sq (∫ x, @radial r x)]

end Mimics.Alignment

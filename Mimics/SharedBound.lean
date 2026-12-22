module

public import Mimics.LabelPairs

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
open scoped ENNReal
variable {r : ℕ}
def coords {C : Config} (l : Fin r ↪ C.Label) : Coordinates r := fun i => (l i).1
def front (z : Coordinates (r+r)) : Coordinates r := fun i => z (i.castAdd r)
def back (z : Coordinates (r+r)) : Coordinates r := fun i => z (Fin.natAdd r i)

def joint (F : SchwartzMap (Coordinates r) ℂ) (t u : ℝ) (z : Coordinates (r+r)) :=
  F (shift (front z) t) * conj (F (shift (back z) u))

theorem row_sum (F : SchwartzMap (Coordinates r) ℂ) (C : Config) (t : ℝ)
    (ht : weightSum (move t C) ≠ ∞) :
    Summable (fun l : Fin r ↪ C.Label => ‖F (shift (coords l) t)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => radial_plain _ _)
    ((env_sum C t ht r).1.mul_left (cost F))

theorem joint_shared (F : SchwartzMap (Coordinates r) ℂ) (C : Config) (t u : ℝ)
    (ht : weightSum (move t C) ≠ ∞) (hu : weightSum (move u C) ≠ ∞) :
    (1+|t-u|)^2 * ‖stat F t C * conj (stat F u C) - C.factorialSum (joint F t u)‖ ≤
    4 * cost F^2 * (loadAt r t C * loadAt r u C) := by
  let f := fun l : Fin r ↪ C.Label => F (shift (coords l) t)
  let k := fun l : Fin r ↪ C.Label => F (shift (coords l) u)
  have hf : Summable (fun l => ‖f l‖) := row_sum F C t ht
  have hk : Summable (fun l => ‖conj (k l)‖) := by
    simpa only [Complex.norm_conj] using row_sum F C u hu
  have hx := env_sum C t ht r
  have hy := env_sum C u hu r
  have hn (s : ℝ) (l : Fin r ↪ C.Label) : 0 ≤ env s l := radial_nn _
  have henv := hx.1.mul_of_nonneg hy.1 (hn t) (hn u)
  change (1+|t-u|)^2 * ‖(∑' l, f l) * conj (∑' l, k l) - _‖ ≤ _
  rw [Complex.conj_tsum,tsum_mul_tsum_of_summable_norm hf hk]
  refine (skipped_sum restrictPair_inj (hf.mul_norm hk)
    (henv.mul_left (4 * cost F^2)) (fun p => mul_nonneg (by positivity)
      (mul_nonneg (hn t p.1) (hn u p.2))) (sq_nonneg _) ?_).trans ?_
  · intro p hp
    obtain ⟨i,j,hij⟩ := shared_pair p hp
    have he : coords p.1 i = coords p.2 j := congrArg (fun l : C.Label => l.1) hij
    rw [norm_mul,Complex.norm_conj]
    simpa only [one_pow,mul_one] using! separated F (coords p.1) (coords p.2) i j t u 1
      zero_le_one le_rfl (by rw [he,sub_self,abs_zero];norm_num)
  · rw [tsum_mul_left,← tsum_mul_tsum_of_summable_norm hx.1.norm hy.1.norm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hx.2 hy.2 (tsum_nonneg (hn u)) (load_nonneg _ _ _)) (by positivity)

end Mimics.Alignment

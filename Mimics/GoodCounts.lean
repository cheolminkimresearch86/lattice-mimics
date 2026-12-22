module

public import Mimics.GoodMean
public import Mimics.QuadLaw

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Cover Parity Frequency Thin
variable {M L t n : ℕ}


theorem avg_tally (hm : 0 < M) (f : Finset (Fin M) → ℕ → ℕ)
    (h : ∀ a, avg M L t (fun T => (f T a:ℝ)) = avg M L t (fun T => (f T 0:ℝ)))
    (a n : ℕ) :
    avg M L t (fun T => (tally (f T) a n:ℝ)) =
    n * avg M L t (fun T => (tally (f T) 0 M:ℝ)) / M := by
  have hh (i k : ℕ) : avg M L t (fun T => (tally (f T) i k:ℝ)) =
      k * avg M L t (fun T => (f T 0:ℝ)) := by
    unfold avg tally at *
    simp only [Nat.cast_sum,mul_sum]
    rw [sum_comm]
    simp_rw [h]
    simp [mul_sum]
  rw [hh,hh]
  field_simp

theorem integer_mean (hm : 0 < M) (hl : L ≤ M) (ht : t ≤ L) (a n : ℕ) :
    avg M L t (fun T => (tally (bit T) a n:ℝ)) = (n:ℝ)*t/M := by
  have hw := fixed_dist hm hl ht
  rw [avg_tally hm bit (avg_bit hm hl ht)]
  have hc : avg M L t (fun T => (tally (bit T) 0 M:ℝ)) = t := by
    calc
      _ = ∑ T, Thin.dist M L t T * (t:ℝ) := by
        refine sum_congr rfl fun T _ => ?_
        by_cases h : Thin.dist M L t T = 0
        · simp [h]
        dsimp only
        rw [bit_full hm,hw.rank _ h]
      _ = _ := by rw [← sum_mul,hw.norm,one_mul]
  rw [hc]

theorem half_mean (hm : 0 < M) (he : M%2=0) (hl : L ≤ M) (ht : t ≤ L) (a n : ℕ) :
    avg M L t (fun T => (tally (mark T) a n:ℝ)) = (n:ℝ) * cyclic M L t / M := by
  rw [avg_tally hm mark (avg_mark hm he hl ht)]
  simp only [avg,marked_turn,oddCount,cyclic]

def edges (T : Finset (Fin M)) (a n : ℕ) := (line (arc T a n) : ℝ)

theorem half_error (hm : 0 < M) (he : M%2=0) (hl : L ≤ M) (ht : t ≤ L)
    (a n : ℕ) (U : Finset (Fin M)) :
    |(tally (mark U) a n:ℝ) - (n:ℝ) * cyclic M L t / M| ≤
      |edges U a n - avg M L t (fun T => edges T a n)| + 1 := by
  have hw := fixed_dist hm hl ht
  have hh (T : Finset (Fin M)) :
      edges T a n ≤ (tally (mark T) a n:ℝ) ∧
      (tally (mark T) a n:ℝ) ≤ edges T a n + 1 := by
    unfold edges
    exact_mod_cast (show line (arc T a n) ≤ tally (mark T) a n ∧
      tally (mark T) a n ≤ line (arc T a n) + 1 by have := arc_marks T a n; omega)
  have hp : avg M L t (fun T => edges T a n) ≤ (n:ℝ) * cyclic M L t / M := by
    rw [← half_mean hm he hl ht]
    exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hh T).1 (hw.nn T)
  have hu : (n:ℝ) * cyclic M L t / M ≤ avg M L t (fun T => edges T a n) + 1 := by
    rw [← half_mean hm he hl ht]
    calc
      _ ≤ avg M L t (fun T => edges T a n + 1) :=
        sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hh T).2 (hw.nn T)
      _ = _ := by simp only [avg,mul_add,mul_one,sum_add_distrib,hw.norm]
  have hx := le_abs_self (edges U a n - avg M L t (fun T => edges T a n))
  have hy := neg_le_abs (edges U a n - avg M L t (fun T => edges T a n))
  exact abs_le.mpr ⟨by linarith [(hh U).1],by linarith [(hh U).2]⟩

end Mimics.Quad

module

public import Mimics.QuadGram
public import Mimics.QuadSplit

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}


def test (m : Fin s → ℤ) (y : Fin s → Fin M) := ∏ i, mode (m i) (y i)
def rowDet (F : Fin M → Fin s → ℂ) (y : Fin s → Fin M) :=
  (Matrix.of fun i k => F (y i) k).det
def signed (σ : Equiv.Perm (Fin s)) := ((Equiv.Perm.sign σ : ℤ) : ℂ)
def mixed (w : Fin M → ℝ) (F : Fin M → Fin s → ℂ) (m : Fin s → ℤ) :=
  ∑ y : Fin s → Fin M, (∏ i, (w (y i) : ℂ)) * test m y * rowDet F y * conj (rowDet F y)

theorem row_expansion (F : Fin M → Fin s → ℂ) (y : Fin s → Fin M) :
    rowDet F y = ∑ σ : Equiv.Perm (Fin s), signed σ * ∏ i, F (y i) (σ i) := by
  rw [rowDet,← det_transpose,det_apply']
  rfl

theorem double_expansion (w : Fin M → ℝ) (F : Fin M → Fin s → ℂ) (m : Fin s → ℤ) :
    mixed w F m = ∑ σ : Equiv.Perm (Fin s), ∑ τ : Equiv.Perm (Fin s),
      signed σ * conj (signed τ) * ∏ i, gram w F (m i) (σ i) (τ i) := by
  unfold mixed
  simp only [row_expansion,map_sum,map_mul,map_prod,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  conv_rhs => simp only [gram,Fintype.prod_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [test,prod_mul_distrib]
  ring

theorem mixed_transfer {w v : Fin M → ℝ} {F : Fin M → Fin s → ℂ}
    (m : Fin s → ℤ) (h : ∀ i k l, gram w F (m i) k l = gram v F (m i) k l) :
    mixed w F m = mixed v F m := by
  rw [double_expansion,double_expansion]
  simp_rw [h]

theorem source_mixed (w : Fin M → ℝ) (m : Fin s → ℤ) :
    ∑ y : Fin s → Fin M, (source w y:ℂ) * test m y = mixed w mono m := by
  refine sum_congr rfl fun y _ => ?_
  have h : rowDet mono y = altDet y := by
    unfold rowDet altDet
    congr 1
  rw [h,source,Complex.ofReal_mul,Complex.ofReal_prod,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  ring

theorem source_modes {w v : Fin M → ℝ} (h : Match (H+s-1) w v)
    (m : Fin s → ℤ) (hm : ∀ i, |m i| ≤ H) :
    ∑ y : Fin s → Fin M, (source w y:ℂ) * test m y =
    ∑ y : Fin s → Fin M, (source v y:ℂ) * test m y := by
  rw [source_mixed,source_mixed]
  exact mixed_transfer m (fun i => mono_match h (hm i))

theorem source_mass {w v : Fin M → ℝ} (h : Match (H+s-1) w v) :
    ∑ y : Fin s → Fin M, source w y = ∑ y : Fin s → Fin M, source v y := by
  apply Complex.ofReal_injective
  simpa [test] using source_modes h (fun _ => 0) (by simp)

end Mimics.Quad

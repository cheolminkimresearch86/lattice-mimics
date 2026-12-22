module

public import Mimics.RayBounds

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t r k : ℕ} {x y d q B : ℝ}


def disp (j y : Fin M) := if y.val ≤ j.val then j.val-y.val else M-(y.val-j.val)

theorem disp_prop {j y : Fin M} (h : j ≠ y) :
    0 < disp j y ∧ disp j y < M ∧ min (disp j y) (M - disp j y) = sep j y := by
  unfold disp sep gapN
  split <;> omega

theorem sep_symm (j y : Fin M) : sep y j = sep j y := by unfold sep gapN;omega

def pot (M r : ℕ) (x : ℝ) := if sn M x = 0 then log (sn M r) else log (sn M x)
def kernel (j y : Fin M) (q : ℝ) (k : ℕ) :=
  pot M (sep j y) (k-q-j.val) - pot M (sep j y) (k-q-y.val)

theorem pot_neg (M r : ℕ) (x : ℝ) : pot M r (-x) = pot M r x := by simp only [pot,sn_neg]

theorem pot_period (hm : 0 < M) (r : ℕ) (x : ℝ) : pot M r (x+M) = pot M r x := by
  simp only [pot,sn_period hm]

theorem pot_zero (M r : ℕ) : pot M r 0 = log (sn M r) := by simp [pot,sn,angle]

theorem pot_exact (r : ℕ) (hx : x ≠ 0) (hb : |x| < M) :
    pot M r x = log (sn M x) :=
  ite_eq_right (abs_ne_zero.mpr (sin_angle_ne hb hx))

theorem pot_disp {j y : Fin M} (_h : j ≠ y) (x : ℝ) :
    pot M r (x-((j.val:ℝ)-y.val)) = pot M r (x-disp j y) := by
  have hm : 0 < M := by have := j.isLt;omega
  unfold disp
  split
  next hy => rw [Nat.cast_sub hy]
  next hy =>
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),← pot_period hm r
      (x-((M:ℝ)-(y.val-j.val)))]
    congr 1
    ring

theorem pot_ray {d : ℕ} (hd : 0 < d) (ht : d < M) (hr : min d (M-d) = r)
    (hx : 0 ≤ x) (hu : x < M) :
    pot M r (x-d) - pot M r x = ray M d x := by
  have hl : (0:ℝ) < d := by exact_mod_cast hd
  have hm : (d:ℝ) < M := by exact_mod_cast ht
  have he : pot M r d = log (sn M r) := by
    rw [pot_exact _ hl.ne' (by rwa [abs_of_pos hl]),← hr]
    cases le_total d (M-d) with
    | inl h => rw [min_eq_left h]
    | inr h => rw [min_eq_right h,Nat.cast_sub ht.le,sn_sub (by omega)]
  rw [ray]
  split
  next h =>
    rcases h with h|h
    · rw [h,zero_sub,pot_neg,he,pot_zero,sub_self]
    · rw [h,sub_self,pot_zero,he,sub_self]
  next h =>
    rw [pot_exact _ (sub_ne_zero.mpr (not_or.mp h).2) (abs_lt.mpr ⟨by linarith,by linarith⟩),
      pot_exact _ (not_or.mp h).1 (by rwa [abs_of_nonneg hx])]

theorem kernel_period (j y : Fin M) (q : ℝ) (k : ℕ) : kernel j y q (k+M) = kernel j y q k := by
  have hm : 0 < M := by have := j.isLt;omega
  have he (z : Fin M) : ((k+M:ℕ):ℝ)-q-z.val = ((k:ℝ)-q-z.val)+M := by push_cast;ring
  rw [kernel,kernel,he j,he y,pot_period hm,pot_period hm]

theorem kernel_right {j y : Fin M} (h : j ≠ y) {a : ℕ} {v : ℝ}
    (he : (a:ℝ)-q-y.val = v) (hv : 0 ≤ v) (hu : v ≤ 1) (hk : k < M/2) :
    kernel j y q (a+k) = ray M (disp j y) (k+v) := by
  have ho : (k:ℝ)+1 < M := by exact_mod_cast (show k+1 < M by omega)
  obtain ⟨h1,h2,h3⟩ := disp_prop h
  rw [kernel,Nat.cast_add,show (a:ℝ)+k-q-j.val = (k+v)-((j.val:ℝ)-y.val) by linarith,
    show (a:ℝ)+k-q-y.val = k+v by linarith,pot_disp h]
  exact pot_ray h1 h2 h3 (by positivity) (by linarith)

theorem kernel_left {j y : Fin M} (h : j ≠ y) {a : ℕ} {v : ℝ}
    (he : (a:ℝ)-q-y.val = v) (hv : 0 ≤ v) (hu : v ≤ 1) (hk : k < M/2) :
    kernel j y q (a+M-1-k) = ray M (disp y j) (k+(1-v)) := by
  have hm : 0 < M := by omega
  have ho : (k:ℝ)+1 < M := by exact_mod_cast (show k+1 < M by omega)
  obtain ⟨h1,h2,h3⟩ := disp_prop h.symm
  rw [sep_symm] at h3
  rw [kernel,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,
    show (a:ℝ)+M-1-k-q-j.val = -((k+(1-v))-((y.val:ℝ)-j.val))+M by linarith,
    show (a:ℝ)+M-1-k-q-y.val = -(k+(1-v))+M by linarith,pot_period hm,pot_period hm,
    pot_neg,pot_neg,pot_disp h.symm]
  exact pot_ray h1 h2 h3 (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by linarith)

end Mimics.Quad

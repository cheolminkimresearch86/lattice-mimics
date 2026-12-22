module

public import Mimics.LocalDegree
public import Mimics.QuadLabels
public import Mimics.ScalarTransfer

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t s n D : ℕ} {γ : ℝ}


def beam (d : ℕ) (y j : Fin M) :=
  ∑ i : Fin (d+1), mode i.val j * conj (mode i.val y)

def taper (d : ℕ) (y j : Fin M) := ‖beam d y j‖^2 / (d+1:ℝ)^2
def window (γ : ℝ) (n : ℕ) (y j : Fin M) :=
  ∏ i ∈ range n, taper (width γ M (i+1)) y j

def Null (D : ℕ) (w : Fin M → ℝ) := ∀ b : ℤ, |b| ≤ D → sums w b = 0

theorem taper_null {w : Fin M → ℝ} {d : ℕ} (h : Null (D+d) w) (y : Fin M) :
    Null D (fun j => w j * taper d y j) := by
  intro b hb
  have hu (i k : Fin (d+1)) :
      (∑ j, (w j:ℂ) * ((mode i.val j * conj (mode i.val y) *
        (conj (mode k.val j) * mode k.val y)) / (d+1:ℂ)^2) * mode b j) = 0 := by
    have ht : |b+i.val+ -(k.val:ℤ)| ≤ ((D+d:ℕ):ℤ) := by
      rw [abs_le] at hb ⊢
      omega
    calc
      _ = sums w (b+i.val+ -(k.val:ℤ)) *
          (conj (mode i.val y) * mode k.val y / (d+1:ℂ)^2) := by
        rw [sums,sum_mul]
        refine sum_congr rfl fun j _ => ?_
        change _ = (w j:ℂ) * mode _ j * _
        rw [mode_add,mode_add,mode_neg]
        ring
      _ = _ := by rw [h _ ht,zero_mul]
  unfold sums
  simp only [taper,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,beam,map_sum,map_mul,starRingEnd_self_apply,sum_mul,mul_sum,
    Finset.sum_div]
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  rw [sum_comm]
  exact sum_eq_zero fun i _ => hu i k

theorem window_null {w : Fin M → ℝ} (h : Null (D + modesUsed γ M n) w) (y : Fin M) :
    Null D (fun j => w j * window γ n y j) := by
  induction n generalizing D with
  | zero => simpa [modesUsed,window] using h
  | succ k ih =>
    have hh : Null (D + width γ M (k+1) + modesUsed γ M k) w := by
      simp only [modesUsed,sum_range_succ] at h ⊢
      rwa [Nat.add_right_comm, Nat.add_assoc]
    have he := taper_null (ih hh) y
    simpa only [window,prod_range_succ,mul_assoc] using he

theorem window_nn (γ : ℝ) (n : ℕ) (y j : Fin M) : 0 ≤ window γ n y j :=
  prod_nonneg fun _ _ => by unfold taper; positivity

theorem localized_null (he : M%2=0) (T : Finset (Fin M)) (y : Fin M)
    (hu : 2*(D + modesUsed γ M n) < M - oddCount T) :
    Null D (fun j => perturb T j * window γ n y j) :=
  window_null (fun _ hb => perturb_null he hu hb) y

end Mimics.Quad

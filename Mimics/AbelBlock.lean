module

public import Mimics.GateControl

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t n : ℕ} {A B : ℝ} {f w F : ℕ → ℝ}


def block (f : ℕ → ℝ) (a n : ℕ) := ∑ i ∈ range n, f (a+i)

theorem block_end (f : ℕ → ℝ) (a n : ℕ) :
    block f a (n+1) = block f a n + f (a+n) := sum_range_succ _ _

theorem block_add (f : ℕ → ℝ) (a n m : ℕ) :
    block f a (n+m) = block f a n + block f (a+n) m := by
  simp [block,sum_range_add,add_assoc]

theorem abel_aux {a : ℕ} (ha : 0 ≤ A)
    (hD : ∀ k ≤ n+1, |block f a k| ≤ A)
    (hV : ∀ k < n, |w (a+k) - w (a+(k+1))| ≤ F (a+(k+1)) - F (a+k)) :
    |block (f*w) a (n+1) - block f a (n+1)*w (a+n)| ≤ A*(F (a+n) - F a) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    have hi := ih (fun k hk => hD k (by omega)) (fun k hk => hV k (by omega))
    rw [block_end,block_end f a (n+1)]
    simp only [Pi.mul_apply]
    rw [show block (f*w) a (n+1) + f (a+(n+1))*w (a+(n+1)) -
         (block f a (n+1)+f (a+(n+1)))*w (a+(n+1)) =
         block (f*w) a (n+1) - block f a (n+1)*w (a+n) +
           block f a (n+1)*(w (a+n)-w (a+(n+1))) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul (hD (n+1) (by omega)) (hV n (by omega)) (abs_nonneg _) ha]

theorem abel_bound {a : ℕ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hD : ∀ k ≤ n, |block f a k| ≤ A)
    (hW : ∀ k < n, |w (a+k)| ≤ B)
    (hF : ∀ k < n, |F (a+k)| ≤ 13*B)
    (hV : ∀ k, k+1 < n → |w (a+k) - w (a+(k+1))| ≤ F (a+(k+1)) - F (a+k)) :
    |block (f*w) a n| ≤ 27*A*B := by
  cases n with
  | zero => simp [block]; positivity
  | succ n =>
    have hi := abel_aux (F:=F) ha hD (fun k hk => hV k (by omega))
    have hx := (abs_le.mp (hF n (by omega))).2
    have hy := (abs_le.mp (hF 0 (by omega))).1
    simp only [Nat.add_zero] at hy
    have hu := mul_le_mul_of_nonneg_left
      (show F (a+n) - F a ≤ 26*B by linarith) ha
    have hc := mul_le_mul (hD (n+1) le_rfl) (hW n (by omega)) (abs_nonneg _) ha
    have ht := abs_sub_abs_le_abs_sub (block (f*w) a (n+1)) (block f a (n+1)*w (a+n))
    rw [abs_mul] at ht
    linarith

def gaugeVar (B : ℝ) (u : ℕ) (b : Bool) (x : ℝ) := 4*B*u + if b then x else -x

theorem gaugeVar_bound (hb : 0 ≤ B) {u : ℕ} (hu : u ≤ 3) {x : ℝ} (hx : |x| ≤ B)
    (b : Bool) : |gaugeVar B u b x| ≤ 13*B := by
  have h : (u:ℝ) ≤ 3 := by exact_mod_cast hu
  unfold gaugeVar
  rw [abs_le] at *
  split <;> constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) u]

theorem gaugeVar_step (hb : 0 ≤ B) {u v : ℕ} (hu : u < v) {x y : ℝ}
    (hx : |x| ≤ B) (hy : |y| ≤ B) (b c : Bool) :
    |x-y| ≤ gaugeVar B v c y - gaugeVar B u b x := by
  have h : (u:ℝ)+1 ≤ v := by exact_mod_cast hu
  unfold gaugeVar
  rw [abs_le] at *
  split_ifs <;> constructor <;> nlinarith

end Mimics.Quad

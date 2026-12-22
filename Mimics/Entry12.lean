module

public import Mimics.SineRound12
public import Mimics.Schur12

@[expose] public section
noncomputable section
open Real
namespace Mimics.Cert
set_option maxHeartbeats 800000

def numerator (k v : ℕ) (z : ℤ) : ℤ :=
  -((-1:ℤ)^k * cut z * num oneW (z.natAbs*pn) (v*pq) 30) * pq

def divisor (d v : ℕ) := den (v*pq) 30 * pn * d

def validEntry (u v d k : ℕ) (w : ℤ) : Bool :=
  let z := offset u v k d
  decide (2*z.natAbs ≤ v) && decide (w % 3 = 0) &&
  close (numerator k v z) (divisor d v) w scale unit

theorem signed_exact (k : ℕ) (z : ℤ) {v d : ℕ} (hv : 0 < v) (hd : 0 < d) :
    (numerator k v z:ℝ)/divisor d v = -signed k v z / (pi0*d) := by
  have hq := pq_pos
  have hp := pn_pos
  have hy := Nat.mul_pos hv hq
  have hw := den_pos hy 30
  have he := trunc_exact oneW (z.natAbs*pn) (v*pq) 30 hy
  have ht : (↑(z.natAbs*pn):ℝ)/↑(v*pq) = arg v z := by
    unfold arg pi0
    rw [Nat.cast_mul,Nat.cast_mul]
    field_simp
  rw [ht] at he
  unfold numerator divisor signed pi0
  rw [Int.cast_mul,Int.cast_neg,Int.cast_mul,he]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    Nat.cast_mul]
  field_simp

def exactEntry (a : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 1-a else -Real.sin (π*a*d)/(π*d)

theorem entry_error {u v d k : ℕ} {w : ℤ} (hv : 0 < v) (hd : 0 < d)
    (h : validEntry u v d k w = true) :
    |exactEntry (u/(v:ℝ)) d - (w:ℝ)/scale| ≤ 1/(unit:ℝ) := by
  let z := offset u v k d
  simp only [validEntry,Bool.and_eq_true,decide_eq_true_eq] at h
  have hn : 0 < divisor d v := Nat.mul_pos (Nat.mul_pos (den_pos (Nat.mul_pos hv pq_pos) _) pn_pos) hd
  have hc := close_spec hn scale_pos unit_pos h.2
  rw [signed_exact _ _ hv hd] at hc
  have hp := reciprocal_error hd _ _ (reduced hv (show z = offset u v k d from rfl) h.1.1)
  rw [exactEntry,ite_eq_right hd.ne']
  refine le_trans (abs_sub_le _ (-signed k v z/(pi0*d)) _) ?_
  refine le_trans (add_le_add hp.le hc) ?_
  norm_num [unit]

theorem agrees {a : ℝ} (ha : 0 < a) {n : ℕ} (i j : Fin n) :
    (1 - Arc.block a (Gaps.sites n)) i j = exactEntry a (gap i.val j.val) := by
  rw [Matrix.sub_apply,Matrix.one_apply,Arc.block,Matrix.of_apply,Kernel]
  by_cases h : i = j
  · subst j
    simp [exactEntry,gap]
  rw [ite_eq_right h,zero_sub]
  have hg : 0 < gap i.val j.val := by unfold gap;omega
  have hg' : 0 < (gap i.val j.val : ℝ) := by positivity
  rw [exactEntry,ite_eq_right hg.ne']
  have he : Work2.sineKernel (a*((Gaps.sites n i:ℝ)-Gaps.sites n j)) =
      Work2.sineKernel (a*gap i.val j.val) := by
    simp only [Gaps.sites,Int.cast_natCast,gap]
    rcases le_total i.val j.val with hij|hji
    · rw [Nat.sub_eq_zero_of_le hij,zero_add,Nat.cast_sub hij,←Work2.sineKernel_neg]
      congr 1
      ring
    · rw [Nat.sub_eq_zero_of_le hji,add_zero,Nat.cast_sub hji]
  rw [he,Work2.sineKernel_of_ne_zero (by positivity),←mul_assoc]
  field_simp

end Mimics.Cert

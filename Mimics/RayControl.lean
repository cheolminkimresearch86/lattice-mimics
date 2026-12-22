module

public import Mimics.RayMesh

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t n : ℕ} {A B : ℝ} {f w F : ℕ → ℝ}


open Frequency Labels
variable {β : ℝ} {T : Finset (Fin M)} {y : Fin M}

theorem reverse_marks (h : Good L t β A y T) :
    Controlled A (backward M (y.val+1) (centered (mark T) (cyclic M L t/M))) (M/2) := by
  intro k hk
  rw [block_back _ (by omega),block_center,← mul_div_assoc]
  rw [show y.val+1+M-k = leftStart y k by unfold leftStart;omega]
  exact (h.2 k (by omega)).2.2.2

theorem direct_marks (h : Good L t β A y T) :
    Controlled A (forward (y.val+1) (centered (mark T) (cyclic M L t/M))) (M/2) := by
  intro k hk
  have he (f : ℕ → ℝ) (a : ℕ) : block (forward a f) 0 k = block f a k := by simp [block,forward]
  rw [he,block_center,← mul_div_assoc]
  exact (h.2 k (by omega)).2.2.1

theorem direct_bits (h : Good L t β A y T) :
    Controlled A (forward y.val (centered (bit T) (t/(M:ℝ)))) (M/2) := by
  intro k hk
  have he (f : ℕ → ℝ) (a : ℕ) : block (forward a f) 0 k = block f a k := by simp [block,forward]
  rw [he,block_center,← mul_div_assoc]
  exact (h.2 k (by omega)).1

theorem radius_room (ha : 2 ≤ A) (k : ℕ) : radius A (k+1)+1 ≤ radius (3*A) k := by
  have hp : 0 < A := by linarith
  have hh : 1 ≤ (1+k:ℝ)^(3/4:ℝ) := Real.one_le_rpow (by simp) (by norm_num)
  have hu : (1+((k+1:ℕ):ℝ))^(3/4:ℝ) ≤ 2*(1+k:ℝ)^(3/4:ℝ) := by
    have hr : (1+((k+1:ℕ):ℝ)) ≤ 2*(1+k:ℝ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have he := Real.rpow_le_rpow (by positivity) hr (by norm_num : (0:ℝ) ≤ 3/4)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at he
    exact he.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le
      (by norm_num) (by norm_num)) (by positivity))
  unfold radius
  linarith [mul_le_mul_of_nonneg_left hu hp.le,mul_le_mul_of_nonneg_left hh hp.le]

theorem reverse_bits (ha : 2 ≤ A) (ht : t ≤ M) (h : Good L t β A y T) :
    Controlled (3*A) (backward M y.val (centered (bit T) (t/(M:ℝ)))) (M/2) := by
  intro k hk
  have hm : 0 < M := by have := y.isLt; omega
  have hx := (h.2 (k+1) (by omega)).2.1
  have he : leftStart y (k+1) = y.val+M-k := by unfold leftStart;omega
  rw [pointError,he,tally_end,show y.val+M-k+k=y.val+M by omega,
    Nat.cast_add,Nat.cast_add,Nat.cast_one] at hx
  have hb : (bit T (y.val+M):ℝ) ≤ 1 := by unfold bit;split <;> norm_num
  have ht' : (t:ℝ)/M ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ht)
  rw [block_back _ (by omega),block_center,← mul_div_assoc]
  rw [add_mul,one_mul,add_div] at hx
  have hp : (0:ℝ) ≤ (t:ℝ)/M := by positivity
  have hq := Nat.cast_nonneg (α:=ℝ) (bit T (y.val+M))
  rw [abs_le] at hx ⊢
  constructor <;> linarith [radius_room ha k]

theorem log_control (ha : 2 ≤ A) (he : M%2=0) (ht : t ≤ M) (T : Finset (Fin M)) :
    LogControl L t β A (268920*A) T := by
  intro y hy j hj
  obtain ⟨hy,hg⟩ := (center_iff ..).mp hy
  have h : j ≠ y := fun e => hj (e ▸ hy)
  have hp : 0 ≤ A := by linarith
  have hh : Controlled (3*A) (forward y.val (centered (bit T) (t/(M:ℝ)))) (M/2) := by
    intro n hn
    apply (direct_bits hg n hn).trans
    unfold radius
    gcongr
    linarith
  have hr := mesh_bound hp he h
    (show ((y.val+1:ℕ):ℝ)-1/2-y.val = 1/2 by push_cast;ring)
    (Or.inr (Or.inl rfl)) (mark T) (mark_period T he) _ (direct_marks hg) (reverse_marks hg)
  have hs := mesh_bound (by positivity : 0 ≤ 3*A) he h
    (show (y.val:ℝ)-0-y.val = 0 by ring) (Or.inl rfl)
    (bit T) (by intro k;simp [bit,hit_period]) _ hh (reverse_bits ha ht hg)
  rw [half_kernel,point_kernel hj hy]
  have hn := mul_nonneg hp (psi_pos (sep j y)).le
  constructor
  · linarith [(abs_le.mp hr).2]
  · linarith [(abs_le.mp hs).1]

end Mimics.Quad

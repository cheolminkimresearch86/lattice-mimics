module

public import Mimics.AbelShell

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t n : ℕ} {A B : ℝ} {f w F : ℕ → ℝ}


structure Shape (w : ℕ → ℝ) (r m : ℕ) : Prop where
  near : ∀ k < m, |w k| ≤ 3*log (2+r:ℝ)
  far : ∀ k < m, 4*r ≤ k → |w k| ≤ 4*(r:ℝ)/k
  variation : ∀ B : ℝ, 0 ≤ B → ∃ F : ℕ → ℝ,
    (∀ k < m, |w k| ≤ B → |F k| ≤ 13*B) ∧
    ∀ k, k+1 < m → |w k| ≤ B → |w (k+1)| ≤ B → |w k - w (k+1)| ≤ F (k+1) - F k

variable {r a : ℕ}

theorem interval_bound (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : Controlled A f M) (hw : Shape w r M)
    (hn : a+n ≤ M) (hW : ∀ k < n, |w (a+k)| ≤ B) :
    |block (f*w) a n| ≤ 27*(2*radius A (a+n))*B := by
  obtain ⟨G,hg,hv⟩ := hw.variation B hb
  refine abel_bound (F:=G) (by unfold radius;positivity) hb
    (fun _ hk => control_piece ha hf hn hk) hW (fun k hk => hg _ (by omega) (hW _ hk)) ?_
  intro k hk
  exact hv (a+k) (by omega) (hW k (by omega)) (hW (k+1) hk)

theorem outer_bound (ha : 0 ≤ A) (hr : 0 < r) (hf : Controlled A f M)
    (hw : Shape w r M) (hl : 4*r ≤ a) (h : n ≤ a) (hn : a+n ≤ M) :
    |block (f*w) a n| ≤ 1080*A*r / (a:ℝ)^(1/4:ℝ) := by
  have hp : 0 < a := by omega
  have hx (k : ℕ) (hk : k < n) : |w (a+k)| ≤ 4*(r:ℝ)/a := by
    apply (hw.far _ (by omega) (by omega)).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by simp)
  have hy : (1:ℝ)+((a+n:ℕ):ℝ) ≤ 5*a := by exact_mod_cast (show 1+(a+n) ≤ 5*a by omega)
  apply (interval_bound ha (by positivity : 0 ≤ 4*(r:ℝ)/a) hf hw hn hx).trans
  calc
    _ ≤ 27*(2*(5*A*(a:ℝ)^(3/4:ℝ))) * (4*(r:ℝ)/a) := by
      have := radius_bound ha hy
      gcongr
    _ = _ := by
      have he : (a:ℝ)^(3/4:ℝ) * (a:ℝ)^(1/4:ℝ) = a := by
        rw [← Real.rpow_add (by positivity)]
        norm_num
      field_simp
      linarith [congrArg (fun z : ℝ => A*z) he]

theorem log_floor (r : ℕ) : (1:ℝ)/2 ≤ log (2+r:ℝ) := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at hh
  linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (by simp : (2:ℝ) ≤ 2+r)]

theorem psi_pos (r : ℕ) : 0 < psi r := by
  have : 0 < log (2+r:ℝ) := by linarith [log_floor r]
  unfold psi
  positivity

theorem scale_bound (ha : 0 ≤ A) (hr : 0 < r) (hf : Controlled A f M)
    (hw : Shape w r M) :
    |block (f*w) 0 M| ≤ 22410*A*psi r := by
  have hm : (r:ℝ)^(3/4:ℝ) ≤ (1+r:ℝ)^(3/4:ℝ) := by gcongr; linarith
  have hp : 0 < log (2+r:ℝ) := by linarith [log_floor r]
  have hnear (n : ℕ) (hn : n ≤ M) (hk : n ≤ 4*r) :
      |block (f*w) 0 n| ≤ 810*A*psi r := by
    refine (interval_bound ha (by positivity : 0 ≤ 3*log (2+r:ℝ))
      hf hw (a:=0) (by omega : 0+n ≤ M) (fun k h => hw.near _ (by omega))).trans ?_
    have h := radius_bound ha (show (1:ℝ)+((0+n:ℕ):ℝ) ≤ 5*r by
      exact_mod_cast (show 1+(0+n) ≤ 5*r by omega))
    have h' := h.trans (mul_le_mul_of_nonneg_left hm (by positivity))
    unfold psi
    linarith [mul_le_mul_of_nonneg_right h' hp.le]
  by_cases he : M ≤ 4*r
  · exact (hnear M le_rfl he).trans (by linarith [mul_nonneg ha (psi_pos r).le])
  have hg : (r:ℝ)^(1/4:ℝ) ≤ ((4*r:ℕ):ℝ)^(1/4:ℝ) := by gcongr;omega
  have ht := shell_rec (n:=M-4*r) (by positivity : 0 ≤ 1080*A*r) (by omega : 0 < 4*r)
    (by omega : 4*r + (M-4*r) ≤ M) (fun _ hi _ hk hn => outer_bound ha hr hf hw hi hk hn)
  have hl : 10*(1080*A*r)/(r:ℝ)^(1/4:ℝ) = 10800*A*(r:ℝ)^(3/4:ℝ) := by
    rw [div_eq_iff (by positivity),mul_assoc (10800*A),← Real.rpow_add (by positivity)]
    norm_num
    ring
  have hu := ht.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hg)
  rw [hl] at hu
  have hd : block (f*w) 0 M = block (f*w) 0 (4*r)+block (f*w) (4*r) (M-4*r) := by
    simpa [Nat.add_sub_of_le (show 4*r ≤ M by omega)] using block_add (f*w) 0 (4*r) (M-4*r)
  rw [hd]
  apply (abs_add_le _ _).trans
  have hq : (r:ℝ)^(3/4:ℝ) ≤ 2 * psi r := by
    unfold psi
    linarith [mul_le_mul_of_nonneg_left (log_floor r)
      (by positivity : 0 ≤ (1+r:ℝ)^(3/4:ℝ))]
  linarith [hnear (4*r) (by omega) le_rfl, mul_le_mul_of_nonneg_left hq ha]

end Mimics.Quad

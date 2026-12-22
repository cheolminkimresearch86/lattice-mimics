module

public import Mimics.SineSteps

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle
variable {x y : ℝ} {d n k : ℕ}
def stepV (d : ℕ) := π / (4*d)
def angleK (d k : ℕ) := 2*k*stepV d
def mid (d n : ℕ) := (2*n+1)*stepV d
def approx (d n : ℕ) := tan (stepV d)/tan (mid d n)
theorem stepV_pos (hd : 0 < d) : 0 < stepV d := by unfold stepV;positivity
theorem stepV_eq (hd : 0<d) : 2*d*stepV d = π/2 := by
  unfold stepV;field_simp;norm_num
theorem mid_range (hn : n<d) : 0 < mid d n ∧ mid d n < π/2 := by
  have hd : 0<d := by omega
  have hp := stepV_pos hd
  have he : 2*(n:ℝ)+1 < 2*d := by exact_mod_cast (show 2*n+1<2*d by omega)
  exact ⟨by unfold mid;positivity,(mul_lt_mul_of_pos_right he hp).trans_eq (stepV_eq hd)⟩
theorem half_range (hd : 0<d) : stepV d < π/2 := by simpa [mid] using (mid_range hd).2
theorem tan_plus (hx : 0≤x) (hy : 0≤y) (h : x+y<π/2) :
    tan x + tan y ≤ tan (x+y) := by
  have cx := cos_pos_of_mem_Ioo (show x ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],by linarith⟩)
  have cy := cos_pos_of_mem_Ioo (show y ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],by linarith⟩)
  have cz := cos_pos_of_mem_Ioo (show x+y ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],h⟩)
  have sy := sin_nonneg_of_nonneg_of_le_pi hy (by linarith [pi_pos])
  have sx := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
  rw [tan_eq_sin_div_cos,tan_eq_sin_div_cos,tan_eq_sin_div_cos,div_add_div _ _ cx.ne' cy.ne']
  rw [← sin_add]
  exact div_le_div_of_nonneg_left (sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [pi_pos])) cz (by rw [cos_add];exact sub_le_self _ (mul_nonneg sx sy))
theorem tan_natural (hx : 0≤x) (n : ℕ) (h : n*x<π/2) :
    n*tan x ≤ tan (n*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at h
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    exact (add_le_add (ih (by linarith)) le_rfl).trans (tan_plus (by positivity) hx h)
theorem approx_range (hn : n<d) :
    0 ≤ approx d n ∧ (2*n+1)*approx d n ≤ 1 := by
  have hp := stepV_pos (by omega : 0<d)
  have h1 := mid_range hn
  have h2 := tan_pos_of_pos_of_lt_pi_div_two h1.1 h1.2
  have h3 := tan_pos_of_pos_of_lt_pi_div_two hp (half_range (by omega))
  unfold approx
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_one h2]
  have h4 := tan_natural hp.le (2*n+1) (by push_cast;exact h1.2)
  push_cast at h4;exact h4
theorem diff_formula (hi : 0<n) (hn : n<d) :
    diff (2*d) n = log ((1+approx d n)/(1-approx d n)) := by
  have hd : 0<d := by omega
  have h1 := mid_range hn
  have hm := sin_pos_of_pos_of_lt_pi h1.1 (by linarith [h1.2,pi_pos])
  have cm := cos_pos_of_mem_Ioo (show mid d n ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [h1.1,pi_pos],h1.2⟩)
  have cv := cos_pos_of_mem_Ioo (show stepV d ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [stepV_pos hd,pi_pos],half_range hd⟩)
  have e1 : angle (2*d) ↑(n+1:ℕ) = mid d n+stepV d := by
    unfold angle mid stepV;push_cast;ring
  have e2 : angle (2*d) n = mid d n-stepV d := by
    unfold angle mid stepV;push_cast;ring
  rw [diff,← log_div (length_pos (by omega) (by omega : n+1<2*d)).ne'
    (length_pos hi (by omega : n<2*d)).ne']
  have he : approx d n = (sin (stepV d)*cos (mid d n))/(sin (mid d n)*cos (stepV d)) := by
    unfold approx;rw [tan_eq_sin_div_cos,tan_eq_sin_div_cos];field_simp
  rw [chordL,chordL,e1,e2,sin_add,sin_sub,he]
  congr 1
  have hnz : sin (mid d n)*cos (stepV d) ≠ 0 := by positivity
  rw [one_add_div hnz,one_sub_div hnz,div_div_div_cancel_right₀ hnz,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0),mul_comm (cos (mid d n)) (sin (stepV d))]

end Mimics.Cuts

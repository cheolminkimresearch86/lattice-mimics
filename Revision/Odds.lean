module
public import Mimics.SevenGrid
@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts
set_option maxHeartbeats 1300000
variable {ι : Type} {M : ℕ}

def floorRatio (M : ℕ) := chordL M 1 ^ 2 / (chordL M 2 * chordL M 4)
def A0 (M : ℕ) := chordL M 1 ^ 2 * chordL M 5 ^ 2 / (chordL M 2 ^ 3 * chordL M 4)

theorem cosine_room (hM : 16 ≤ M) : 9/10 < cos (Cycle.angle M 1) := by
  have hm : (16:ℝ) ≤ M := by exact_mod_cast hM
  have hp : (0:ℝ) < M := by linarith
  have hx : Cycle.angle M 1 ≤ 1/4 := by
    rw [Cycle.angle,mul_one,div_le_iff₀ hp]
    linarith [pi_lt_four]
  have h0 : 0 ≤ Cycle.angle M 1 := by unfold Cycle.angle; positivity
  nlinarith [one_sub_sq_div_two_le_cos (x:=Cycle.angle M 1)]

theorem chord_ratios (hM : 16 ≤ M) :
    1/8 ≤ floorRatio M ∧ A0 M ≤ 25/(32*cos (Cycle.angle M 1)^2) ∧
    25/(32*cos (Cycle.angle M 1)^2) < 1 := by
  have hx := length_pos (n:=1) (M:=M) (by decide) (by omega)
  have hy := length_pos (n:=2) (M:=M) (by decide) (by omega)
  have hz := length_pos (n:=4) (M:=M) (by decide) (by omega)
  have hw := length_pos (n:=5) (M:=M) (by decide) (by omega)
  have h1 := chord_step (n:=1) (M:=M) (by decide) (by omega)
  have h2 := chord_step (n:=2) (M:=M) (by decide) (by omega)
  have h3 := chord_step (n:=3) (M:=M) (by decide) (by omega)
  have h4 := chord_step (n:=4) (M:=M) (by decide) (by omega)
  norm_num at h1 h2 h3 h4
  have hc := cosine_room hM
  have hc' : 0 < cos (Cycle.angle M 1) := by linarith
  have he := (step_rel M 1).resolve_right (by decide)
  have he0 : chordL M 0 = 0 := by simp [chordL,Cycle.angle]
  norm_num [he0] at he
  refine ⟨?_,?_,?_⟩
  · rw [floorRatio,le_div_iff₀ (by positivity)]
    have hy' : chordL M 2 ≤ 2*chordL M 1 := by linarith
    have hz' : chordL M 4 ≤ 4*chordL M 1 := by linarith
    linarith only [mul_le_mul hy' hz' hz.le (by positivity)]
  · rw [A0,div_le_div_iff₀ (by positivity) (by positivity)]
    have hw1 : chordL M 5 ≤ 5/2*chordL M 2 := by linarith
    have hw2 : chordL M 5 ≤ 5/4*chordL M 4 := by linarith
    have h := mul_le_mul hw1 hw2 hw.le (by positivity)
    rw [he] at h ⊢
    linarith only [mul_le_mul_of_nonneg_left h
      (show 0 ≤ (chordL M 1)^2 * (32*cos (Cycle.angle M 1)^2) by positivity)]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

theorem sharp_odds (G : Blocks ι M) (i : ι) (hs : Sparse G)
    (T : Finset (Fin M)) (hc : Canon G T) (hi : Eligible G T i) :
    1/64 ≤ floorRatio M ^ 2 ∧ floorRatio M ^ 2 ≤ exp (force G T i) ∧
      exp (force G T i) ≤ A0 M ^ 2 ∧ A0 M ^ 2 < 1 := by
  have hM : 16 ≤ M := by have := hs.2 i;omega
  have hx := length_pos (n:=1) (M:=M) (by decide) (by omega)
  have hy := length_pos (n:=2) (M:=M) (by decide) (by omega)
  have hz := length_pos (n:=4) (M:=M) (by decide) (by omega)
  have hw := length_pos (n:=5) (M:=M) (by decide) (by omega)
  obtain ⟨h1,h2⟩ := price G i T hc hi
  obtain ⟨hl,hu,hc'⟩ := chord_ratios hM
  refine ⟨by nlinarith,?_,?_,?_⟩
  · rw [← log_le_log_iff (by unfold floorRatio; positivity) (exp_pos _),log_exp,
        log_pow,floorRatio,log_div (by positivity) (by positivity),log_pow,log_mul hy.ne' hz.ne']
    push_cast
    linarith
  · rw [← log_le_log_iff (exp_pos _) (by unfold A0; positivity),log_exp,
        log_pow,A0,log_div (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow,log_pow]
    push_cast
    linarith
  · have ha : 0 < A0 M := by unfold A0; positivity
    nlinarith [hu.trans_lt hc']

theorem free_probability (G : Blocks ι M) (i : ι) (hs : Sparse G)
    (T : Finset (Fin M)) (hc : Canon G T) (hi : Eligible G T i) :
    (1+exp (-force G T i))⁻¹ ∈ Set.Icc (1/65:ℝ) (1/2) := by
  obtain ⟨h1,h2,h3,h4⟩ := sharp_odds G i hs T hc hi
  have h5 := h1.trans h2
  have h6 := h3.trans_lt h4
  have hx := exp_pos (force G T i)
  rw [exp_neg]
  constructor
  · rw [← one_div,one_div_le_one_div (by positivity) (by positivity)]
    have : (exp (force G T i))⁻¹ ≤ 64 := by
      rw [inv_le_iff_one_le_mul₀ hx];linarith
    linarith
  · rw [← one_div,one_div_le_one_div (by positivity) (by positivity)]
    have : 1 ≤ (exp (force G T i))⁻¹ := by
      rw [← one_div,le_div_iff₀ hx];linarith
    linarith
end Mimics.Seven

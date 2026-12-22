module

public import Mimics.ConditionalOdds

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle
variable {n M : ℕ} {ι : Type}
theorem chord_floor (h : 2*n ≤ M) (hm : 0<M) :
    4*n ≤ chordL M n * M := by
  have hc : 2*(n:ℝ) ≤ M := by exact_mod_cast h
  have ht : angle M n ≤ π/2 := by
    unfold angle;rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hc pi_pos.le]
  have he := mul_le_mul_of_nonneg_right (mul_le_sin (by unfold angle;positivity) ht)
    (Nat.cast_nonneg (α:=ℝ) M)
  have he' : 2/π * angle M n * M = 2*n := by unfold angle;field_simp
  rw [he'] at he
  unfold chordL;linarith
theorem chord_top (hm : 0<M) : chordL M 1 * M ≤ 8 := by
  have hp : 0 ≤ angle M 1 := by unfold angle;positivity
  have he : angle M 1 * M = π := by unfold angle;field_simp
  simp only [chordL,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_right (sin_le hp) (Nat.cast_nonneg (α:=ℝ) M),he,pi_le_four]

theorem chord_relation (h : 0<n) : chordL M n^2 =
    chordL M (n-1)*chordL M (n+1)+chordL M 1^2 := by
  let x := angle M n
  let y := angle M 1
  have he : angle M ↑(n-1:ℕ) = x-y := by
    rw [Nat.cast_sub h];unfold x y angle;push_cast;ring
  have he' : angle M ↑(n+1:ℕ) = x+y := by unfold x y angle;push_cast;ring
  unfold chordL
  rw [he,he',Nat.cast_one,sin_add,sin_sub]
  change (2*sin x)^2 = _ + (2*sin y)^2
  linarith only [congrArg (fun t => t*sin y^2) (sin_sq_add_cos_sq x),
    congrArg (fun t => t*sin x^2) (sin_sq_add_cos_sq y)]

theorem step_decay (h : 2≤n) (hu : 2*(n+1) ≤ M) :
    diff M (n-1)-diff M n ≤ 8/(n:ℝ)^2 := by
  have hp : 0<n := by omega
  have hm : 0<M := by omega
  have hl := length_pos (show 0<n-1 by omega) (show n-1<M by omega)
  have hr := length_pos (show 0<n+1 by omega) (show n+1<M by omega)
  have hn := length_pos hp (show n<M by omega)
  have ht := length_pos (show 0<1 by decide) (show 1<M by omega)
  have he : diff M (n-1)-diff M n =
      log ((chordL M n)^2/(chordL M (n-1)*chordL M (n+1))) := by
    rw [diff,diff,Nat.sub_add_cancel hp,log_div (by positivity) (by positivity),
      log_pow,log_mul hl.ne' hr.ne'];push_cast;ring
  rw [he,chord_relation hp,add_div,div_self (by positivity)]
  apply le_trans (log_le_sub_one_of_pos (by positivity))
  rw [add_sub_cancel_left,div_le_div_iff₀ (by positivity) (by positivity)]
  have hl' : 2*(n:ℝ) ≤ chordL M (n-1)*M :=
    (show 2*(n:ℝ) ≤ 4*↑(n-1:ℕ) by exact_mod_cast (show 2*n≤4*(n-1) by omega)).trans
      (chord_floor (by omega) hm)
  have hr' : 4*(n:ℝ) ≤ chordL M (n+1)*M :=
    (show 4*(n:ℝ) ≤ 4*↑(n+1:ℕ) by gcongr;omega).trans (chord_floor hu hm)
  apply le_of_mul_le_mul_left _ (show 0<(M:ℝ)^2 by positivity)
  linarith only [mul_le_mul hl' hr' (by positivity) (by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (chord_top hm) 2) (sq_nonneg (n:ℝ))]

theorem bond_decay (G : Blocks ι M) {i j : ι}
    (h : G.pos i+4<G.pos j) (hu : 2*(G.pos j+1) ≤ M) :
    0 < 2*mixed G i j ∧ 2*mixed G i j ≤ 16/((G.pos j-G.pos i:ℕ):ℝ)^2 := by
  refine ⟨mul_pos two_pos (mixed_pos G i j h),?_⟩
  rw [mixed_dist G i j h]
  apply le_trans (mul_le_mul_of_nonneg_left (step_decay (n:=G.pos j-G.pos i)
    (M:=M) (by omega) (by omega)) (by norm_num))
  exact le_of_eq (by ring)

end Mimics.Cuts

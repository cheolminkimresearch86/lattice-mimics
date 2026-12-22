module

public import Mimics.CutLimit

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {N n r : ℕ} {b : ℕ → ℝ} {H c : ℝ}
theorem center_mass (h : Gain N n H c b) :
    c*H*√(N:ℝ) ≤ mass b (n-n/2) (2*(n/2)+1) := by
  refine h.2.1.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => (h.1 j).1))
  intro j hj;rw [mem_Ico] at *;omega
theorem face_mass (b : ℕ → ℝ) (e : Bool) (hr : 2*r ≤ len n) :
    mass (face (len n) e b) r r = mass b (idx n e r r) r := by
  unfold mass
  rw [sum_Ico_eq_sum_range,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left,← reflect_sum r e (fun j => b (idx n e r r+j))]
  apply sum_congr rfl
  intro j hj;rw [mem_range] at hj
  rw [face,ite_eq_left (by omega : r+j < len n)]
  congr 1
  unfold idx rotate
  cases e <;> simp;omega
theorem ring_mass (h : Gain N n H c b) (hn : N ≤ n)
    (hr : √(N:ℝ) ≤ r) (hu : 4*r ≤ N) (e : Bool) :
    c*√(r:ℝ) ≤ mass (face (len n) e b) r r := by
  rw [face_mass b e (by unfold len;omega)]
  exact h.2.2 r hr hu e
theorem terminal_factor (hN : 0<N) (hn : N ≤ n) :
    factor N (len n:ℝ) (len n) ≤ 4 := by
  have hp : 0 < len n := by unfold len;omega
  have h1 : (N:ℝ) ≤ len n := by exact_mod_cast (show N ≤ len n by unfold len;omega)
  have h2 := log_nonpos (by positivity : 0 ≤ (N:ℝ)/len n)
    ((div_le_one (by positivity)).mpr h1)
  have he : ell N (len n:ℝ) = 1 := by simp [ell,max_eq_left h2]
  rw [factor,he,mul_div_cancel_right₀ (2:ℝ) (by positivity : (len n:ℝ)≠0)]
  have h3 : max 0 (log 2) ≤ 1 := max_le zero_le_one log_two
  linarith only [h3,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2+1)]
theorem whole_bound (hN : 0<N) (hn : N ≤ n) (hu : n ≤ 2*N) {e : ℕ → ℝ}
    (he : ErrorBounds N (len n) 10000 e) :
    |mass e 0 (len n)| ≤ 20000*√(len n:ℝ) := by
  have ht : 1 ≤ (len n:ℝ) := by exact_mod_cast (show 1≤len n by unfold len;omega)
  have hm : (len n:ℝ) ≤ 8*N := by exact_mod_cast (show len n ≤ 8*N by unfold len;omega)
  have hl : ((0+len n-1:ℕ):ℝ) ≤ 2*len n := by
    exact_mod_cast (show 0+len n-1 ≤ 2*len n by omega)
  have hb := (he false).1 _ ht hm 0 (len n) (by unfold len;omega) (by omega) hl
  have he' : mass (face (len n) false e) 0 (len n) = mass e 0 (len n) := by
    apply sum_congr rfl
    intro j hj;rw [mem_Ico] at hj
    simp [face,rotate,show j<len n by omega]
  rw [he'] at hb
  have hh : √(factor N (len n:ℝ) (len n)) ≤ 2 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith only [terminal_factor hN hn]⟩
  exact hb.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans (by linarith))

end Mimics.Cuts

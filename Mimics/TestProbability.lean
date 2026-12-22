module

public import Mimics.ScaleBudget

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {α : Type} [Fintype α] {v : α → ℝ} {e : α → ℕ → ℝ}
variable {D N M L n i : ℕ} {p H ρ : ℝ}
structure Fluct (N D : ℕ) (v : α → ℝ) (e : α → ℕ → ℝ) : Prop where
  law : Law v
  size : 0 < D
  large : D ≤ 5*N
  tail : ∀ w, W D w → V D w ≤ 1 → total D w ≤ 5*N → ∀ u : ℝ, 0 ≤ u →
    Pr v (fun x => 6 + u*√(energy D w) < |dot D w (e x)|) ≤ 4*exp (-(u^2)/32)
theorem fluct_law (h : Size N M) (hl : L ≤ M) (he : M%2 = 0) (hn : Large N n H)
    (hb : |rate M L-ρ| * N ≤ 1) (p : ℝ) :
    Fluct N (len n) (distAt h hl n H p) (errorAt h hl n H p ρ) := by
  have := hn.upper; have := h.large; have := h.wide
  refine ⟨tilts _ _ _ _ _ hn,by unfold len;omega,by unfold len;omega,?_⟩
  intro w hw hv ht u hu
  refine le_trans ?_ (lemma_7_3 (exposure h hl) (tiltAt h hl n H p) (first N n)
    (footprint h n) (by omega) he hl (by unfold len;omega)
    (fun z i => (tilt_range h hl n H p hn z i).1)
    (fun _ => pair_disjoint (grid h) _ _) hw ρ hu)
  apply monoPr (tilts _ _ _ _ _ hn)
  intro x hx
  unfold errorAt at hx
  exact lt_of_le_of_lt (by linarith only [hv,hb,
    mul_le_mul_of_nonneg_left ht (abs_nonneg (rate M L-ρ))]) hx

theorem block_probability (h : Fluct N D v e) (b : Bool)
    (hi : i ≤ Nat.log 2 D) (q : ℕ) :
    Pr v (fun x => band N (2^i) q < |mass (face D b (e x)) (q*2^i) (2^i)|) ≤
      1/64*quota (Nat.log 2 D-i)*quota q := by
  let s := 2^i
  let w := box (q*s) (q*s+s)
  have hn (j) : 0 ≤ w j := by unfold w box;split <;> norm_num
  have hu (j) : w j ≤ 1 := by unfold w box;split <;> norm_num
  have hv := face_V (D:=D) (r:=q*s) b hn hu
    (fun j hj => by simp [w,box,not_le.mpr hj])
    (fun j hj => by unfold w box;split_ifs <;> norm_num; omega)
  have hz : 1 ≤ √(budget N s q) := one_le_sqrt.mpr (by linarith [budget_le N s q])
  have hs : 1 ≤ √(s:ℝ) := one_le_sqrt.mpr (by exact_mod_cast (show 0<s by unfold s;positivity))
  have hp : 0 ≤ level N s q := by unfold level;positivity
  refine le_trans ?_ ((h.tail _ (face_nonneg _ hn) hv (face_total h.large b hu)
    _ hp).trans (charge q (count_levels h.large hi h.size)))
  apply monoPr h.law
  intro x hx
  rw [face_sq,show w = box (q*s) (q*s+s) from rfl,box_dot]
  refine lt_of_le_of_lt ?_ hx
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (box_sq D (q*s) s)) hp))
  change 6+level N s q*√(s:ℝ) ≤ band N s q
  unfold level band
  nlinarith only [one_le_mul_of_one_le_of_one_le hz hs]

theorem tail_probability (h : Fluct N D v e) (b : Bool)
    (hi : i ≤ Nat.log 2 D) :
    Pr v (fun x => cutoff N (2^i) < |weighted D (2^i) (face D b (e x))|) ≤
      1/64*quota (Nat.log 2 D-i) := by
  let s := 2^i
  have hs : 0 < s := by unfold s;positivity
  have hd : s ≤ D := (Nat.pow_le_pow_right (by decide : 0<2) hi).trans
    (Nat.pow_log_le_self 2 h.size.ne')
  have hn (j) : 0 ≤ tailW s j := by unfold tailW invRoot;split <;> positivity
  have hu (j) : tailW s j ≤ 1 := by
    unfold tailW;split
    next ht =>
      exact (div_le_one (by have := hs.trans_le ht;positivity)).mpr
        (one_le_sqrt.mpr (by exact_mod_cast hs.trans_le ht))
    next => norm_num
  have hv := face_V (D:=D) (r:=s) b hn hu
    (fun j hj => by simp [tailW,not_le.mpr hj])
    (fun j hj => by
      rw [tailW,tailW,ite_eq_left hj,ite_eq_left (by omega : s≤j+1)]
      exact invRoot_anti (hs.trans_le hj) (by omega))
  have hz : 1 ≤ √(budget N s 0) := one_le_sqrt.mpr (by linarith [budget_le N s 0])
  have ht := one_le_sqrt.mpr (ell_one N s)
  have hp : 0 ≤ level N s 0 := by unfold level;positivity
  have hz' := (h.tail _ (face_nonneg _ hn) hv (face_total h.large b hu)
    _ hp).trans (charge 0 (count_levels h.large hi h.size))
  refine le_trans ?_ (hz'.trans (mul_le_of_le_one_right
    (mul_nonneg (by norm_num) (quota_pos _)) (by norm_num [quota])))
  apply monoPr h.law
  intro x hx
  rw [face_sq,tail_dot]
  refine lt_of_le_of_lt ?_ hx
  have ht' : √(energy D (tailW s)) ≤ 4*√(ell N s) := by
    refine (sqrt_le_sqrt (tail_sq hs hd h.large)).trans ?_
    rw [sqrt_mul (by norm_num : (0:ℝ)≤10)]
    exact mul_le_mul_of_nonneg_right (by norm_num [sqrt_le_iff]) (sqrt_nonneg _)
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht' hp))
  change 6+level N s 0*(4*√(ell N s)) ≤ cutoff N s
  unfold level cutoff
  nlinarith only [one_le_mul_of_one_le_of_one_le hz ht]

end Mimics.Cuts

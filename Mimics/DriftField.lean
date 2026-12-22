module

public import Mimics.ActiveSites

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
variable {M N n L : ℕ} {H p : ℝ}
def first (N n : ℕ) := 2*N-n
def len (n : ℕ) := 2*n+1
def depth (n j : ℕ) := min j (2*n-j)
def profile (N n : ℕ) (H : ℝ) (j : ℕ) :=
  H / √(N:ℝ) + 1/(2*√((depth n j:ℝ)+1))
structure Large (N n : ℕ) (H : ℝ) : Prop where
  lower : N ≤ n
  upper : n ≤ 2*N
  pos : 1 ≤ H
  room : H ≤ √(N:ℝ)
theorem profile_bounds (h : Large N n H) (j : ℕ) :
    0 ≤ profile N n H j ∧ profile N n H j ≤ 2 := by
  have hp : 0 < H := by linarith [h.pos]
  have h1 : H / √(N:ℝ) ≤ 1 := (div_le_one (hp.trans_le h.room)).mpr h.room
  have h2 : 1 ≤ √((depth n j:ℝ)+1) := one_le_sqrt.mpr (by simp)
  exact ⟨by unfold profile;positivity,(add_le_add h1 (show 1/(2*√((depth n j:ℝ)+1)) ≤ 2-1 from
    (div_le_iff₀ (by positivity)).mpr (by linarith))).trans (by norm_num)⟩

variable (h : Size N M) (hl : L ≤ M) (n : ℕ) (H p : ℝ)
def loc (i : Cand N) := (grid h).pos i+1-first N n
def footprint (_z : Scene M (Cand N)) := pair (grid h) (first N n) (len n)
def tiltAt (z : Scene M (Cand N)) (i : Cand N) :=
  if inner (grid h) (first N n) (len n) i ∧ usable p ((exposure h hl).p z i)
    then profile N n H (loc h n i)/8 else 0
def distAt := joint (exposure h hl) (tiltAt h hl n H p)
def signal := drift (exposure h hl) (tiltAt h hl n H p) (footprint h n)
def errorAt := err (exposure h hl) (tiltAt h hl n H p) (first N n) (len n) (footprint h n)
theorem tilt_range (hn : Large N n H) (z : Scene M (Cand N)) (i : Cand N) :
    tiltAt h hl n H p z i ∈ Set.Icc (0:ℝ) 1 := by
  have ht := profile_bounds hn (loc h n i)
  unfold tiltAt;split <;> constructor <;> linarith
theorem tilts (hn : Large N n H) : Law (distAt h hl n H p) :=
  joint_law _ _ (fun z i => (tilt_range h hl n H p hn z i).1)
theorem tilted_change (hp : 0 < p) (hn : Large N n H)
    (x : Draw (Scene M (Cand N)) (Cand N)) (hx : distAt h hl n H p x ≠ 0)
    (ρ : ℝ) (j : ℕ) (hj : j < len n) :
    A (first N n) (len n) (new (exposure h hl) x) j - ρ =
    signal h hl n H p x.1 j + errorAt h hl n H p ρ x j := by
  let G := grid h
  let B := exposure h hl
  let s := tiltAt h hl n H p
  have h1 : B.w x.1 ≠ 0 := left_ne_zero_of_mul hx
  have h2 : coupled (B.p x.1) (s x.1) x.2 ≠ 0 := right_ne_zero_of_mul hx
  have ha : anchor G L x.1.1 ≠ 0 := left_ne_zero_of_mul h1
  have hc : Canon G x.1.1 := by by_contra hh; simp [anchor,hh] at ha
  have hm : first N n + len n ≤ M := by
    have := hn.upper;have := h.wide; unfold first len;omega
  have hg (i) (hi : (x.2 i).1 ≠ (x.2 i).2) :
      x.2 i = (false,true) ∧ Eligible G x.1.1 i ∧ inner G (first N n) (len n) i := by
    obtain ⟨hu,hv⟩ := cell_live h2 i
    have hs : s x.1 i ≠ 0 := fun hh => hi (hv hh)
    unfold s tiltAt at hs
    split at hs
    next ht =>
      refine ⟨?_,(usable_free h hl x.1 i hp ht.2).1,ht.1⟩
      revert hi hu
      generalize x.2 i = q
      rcases q with ⟨b,c⟩; cases b <;> cases c <;> simp [bit,flipUp]
    next => contradiction
  have he := swap_change G x.1.1 hc x.2 hm hg j hj
  let R := footprint h n x.1
  let v := fun i => delta (B.p x.1 i) (s x.1 i)
  have eq : spread R v j + spread R (fun i => bit (flipUp (x.2 i)) - v i) j =
      spread R (fun i => bit (flipUp (x.2 i))) j := by
    unfold spread;rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> ring
  change A _ _ (turn G x.1.1 (Prod.snd ∘ x.2)) _ - ρ =
    spread R v j + (A _ _ (turn G x.1.1 (Prod.fst ∘ x.2)) j - ρ +
    spread R (fun i => bit (flipUp (x.2 i)) - v i) j)
  change _ = spread R (fun i => bit (flipUp (x.2 i))) j at he
  linarith only [he,eq]

end Mimics.Cuts

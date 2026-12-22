module

public import Mimics.ClippedSine

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

variable {g : ℝ → ℝ} {a' b' m' : ℝ} {Z Y : List ℝ}

open Scalar Pattern
variable {M L r : ℕ} {i : ℤ}

open Mimics.Quad Mimics.Cycle

theorem clip_var (hN : 0 < N) (hm : 0 < M)
    (hb : ∀ y, |clipLog N M y| ≤ A) (hx : |x| ≤ M/2) :
    Variation (-(M/2:ℝ)) (M/2) (fun z => clipLog N M (x-z)) (8*A) := by
  have h1 := Variation.incr (clip_mono hN hm) hb
  have h2 := h1.reflect (x:=(M:ℝ)) (h:=clipLog N M) (fun u _ => by
    rw [sub_eq_neg_add,(clip_period hm N) (-u),clip_even])
  rw [sub_zero,show (M:ℝ)-M/2=M/2 by ring] at h2
  have h3 := Variation.glue (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) M]) h1 h2
  have h4 := h3.reflect (x:=0) (h:=clipLog N M) (fun u _ => by rw [zero_sub,clip_even])
  rw [zero_sub,sub_self] at h4
  have h5 := Variation.glue (by simp) (by positivity) h4 h3
  rw [show 2*A+2*A+(2*A+2*A)=8*A by ring] at h5
  have h6 := h5.reflect (x:=x) (h:=fun z => clipLog N M (x-z)) (fun _ _ => rfl)
  exact h6.slice (by linarith [(abs_le.mp hx).2]) (by linarith [Nat.cast_nonneg (α:=ℝ) M])
    (by linarith [(abs_le.mp hx).1])

theorem clip_cost (hN : (8:ℝ) ≤ N) (he : M=N^7)
    (hz : Budgeted (-(M/2:ℝ)) (M/2) h Z 4) (hx : |x| ≤ M/2) :
    |evalRoots Z (fun z => clipLog N M (x-z)) -
      ∫ z in -(M/2:ℝ)..(M/2), h z * clipLog N M (x-z)| ≤ 84*log N := by
  subst M
  have hn : 0 < N := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  obtain ⟨g,hg,hv⟩ := clip_var hn (by positivity) (clip_size hN) hx
  exact (hz.2 _ g _ (mul_nonneg (by norm_num) (log_nonneg (by linarith : (1:ℝ) ≤ N)))
    ((clip_cont hn _).comp (continuous_const.sub continuous_id)) hg
    (fun z => clip_size hN (x-z))).trans (by linarith)

def meanLog (N M : ℕ) := ∫ z in -(M/2:ℝ)..(M/2), clipLog N M z

theorem clip_mean (hm : 0 < M) (N : ℕ) (x : ℝ) :
    (∫ z in -(M/2:ℝ)..(M/2), clipLog N M (x-z)) = meanLog N M := by
  rw [intervalIntegral.integral_comp_sub_left]
  have hh := (clip_period hm N).intervalIntegral_add_eq (x-M/2) (-(M/2))
  rwa [show x-M/2+(M:ℝ)=x- -(M/2) by ring,show -(M/2:ℝ)+M=M/2 by ring] at hh

end Mimics.Endpoint

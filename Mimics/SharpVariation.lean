module

public import Mimics.ClipCost
public import Mathlib.Algebra.Field.Periodic

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000
open MeasureTheory Mimics.Quad Mimics.Cycle
variable {T A x : ℝ} {f : ℝ → ℝ} {N M : ℕ}

/-- Moving the cut of a full period does not double a variation bound. -/
theorem variation_translate (ht : 0 < T) (hp : Function.Periodic f T)
    (h : Variation 0 T f A) (x : ℝ) :
    Variation (-(T/2)) (T/2) (fun z => f (x-z)) A := by
  have hP : Function.Periodic (fun u z : ℝ => f (u-z)) T := by
    intro u
    funext z
    simp only [show u+T-z=u-z+T by ring,hp (u-z)]
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := hP.exists_mem_Ico ht x (-(T/2))
  rw [he]
  let t := y+T/2
  have hl : 0 ≤ t := by unfold t;linarith
  have hu : t ≤ T := by unfold t;linarith
  obtain ⟨g,hg,ha⟩ := h
  have h1 : Variation (t-T) 0 f (g T - g t) := by
    refine ⟨fun u => g (u+T),?_,by simp⟩
    intro u v hu huv hv
    rw [← hp u,← hp v]
    exact hg _ _ (by linarith) (by linarith) (by linarith)
  have h2 : Variation 0 t f (g t-g 0) :=
    ⟨g,hg.sub le_rfl hu,le_rfl⟩
  obtain ⟨g',hg',ha'⟩ := Variation.glue (by linarith) hl h1 h2
  have h3 : Variation (t-T) t f A := ⟨g',hg',by linarith⟩
  have h4 := h3.reflect (x:=y) (h:=fun z => f (y-z)) (fun _ _ => rfl)
  rwa [show y-t= -(T/2) by unfold t;ring,show y-(t-T)=T/2 by unfold t;ring] at h4

/-- The manuscript's cutoff is at distance 1/N from a zero. -/
def paperLog (N M : ℕ) (y : ℝ) :=
  log (max (2*sn M (1/(N:ℝ))) (2*sn M y))

theorem paper_floor (hn : (2:ℝ) ≤ N) :
    0 < 2*sn (N^7) (1/(N:ℝ)) ∧ 4/(N:ℝ)^8 ≤ 2*sn (N^7) (1/(N:ℝ)) := by
  have hn' : 0 < N := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  have hp : 1 ≤ (N:ℝ)^7 := one_le_pow₀ (by linarith)
  have hu : 1/(N:ℝ) ≤ ((N^7:ℕ):ℝ)/2 := by
    rw [Nat.cast_pow]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hn).trans (by linarith)
  have h := sn_low (by positivity : 0 < N^7) (by positivity) hu
  rw [Nat.cast_pow] at h
  have he : 4/(N:ℝ)^8 = 2*(2*(1/(N:ℝ))/(N:ℝ)^7) := by field_simp;ring
  have hl : 4/(N:ℝ)^8 ≤ 2*sn (N^7) (1/(N:ℝ)) := by rw [he];gcongr
  exact ⟨lt_of_lt_of_le (by positivity) hl,hl⟩

theorem paper_log_cont (hn : (2:ℝ) ≤ N) : Continuous (paperLog N (N^7)) := by
  refine Continuous.log ?_ (fun _ => (lt_max_of_lt_left (paper_floor hn).1).ne')
  unfold sn angle
  fun_prop

theorem paper_log_mono (hn : (2:ℝ) ≤ N) :
    MonotoneOn (paperLog N (N^7)) (Set.Icc 0 (((N^7:ℕ):ℝ)/2)) := by
  have hm : 0 < N^7 := pow_pos (Nat.cast_pos (α:=ℝ) |>.mp (by linarith)) _
  have ha (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (((N^7:ℕ):ℝ)/2)) :
      angle (N^7) x ∈ Set.Icc (0:ℝ) (π/2) := by
    obtain ⟨hx,hu⟩ := hx
    rw [angle]
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr
      (by linarith [mul_le_mul_of_nonneg_left hu pi_pos.le])⟩
  intro x hx y hy he
  have h1 := ha x hx
  have h2 := ha y hy
  have hs : sin (angle (N^7) x) ≤ sin (angle (N^7) y) :=
    strictMonoOn_sin.monotoneOn ⟨by linarith [h1.1,pi_pos],h1.2⟩
      ⟨by linarith [h2.1,pi_pos],h2.2⟩ (by unfold angle;gcongr)
  refine log_le_log (lt_max_of_lt_left (paper_floor hn).1) (max_le_max le_rfl ?_)
  unfold sn
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h1.1 (by linarith [h1.2,pi_pos]))]
  exact mul_le_mul_of_nonneg_left (hs.trans (le_abs_self _)) (by norm_num)

theorem paper_variation (hn : (2:ℝ) ≤ N) (he : M=N^7) (x : ℝ) :
    Variation (-(M/2:ℝ)) (M/2) (fun z => paperLog N M (x-z)) (16*log N) := by
  subst M
  have hn' : 0 < N := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  have hm : 0 < N^7 := pow_pos hn' _
  let T := ((N^7:ℕ):ℝ)
  have ht : 0 < T := by unfold T;positivity
  have hp : Function.Periodic (paperLog N (N^7)) T := by
    intro y;unfold paperLog T;rw [sn_period hm]
  apply variation_translate ht hp
  have h1 : Variation 0 (T/2) (paperLog N (N^7)) (8*log N) := by
    refine ⟨paperLog N (N^7),fun u v hu huv hv => ?_,?_⟩
    · exact (abs_of_nonneg (sub_nonneg.mpr (paper_log_mono hn
        ⟨hu,huv.trans hv⟩ ⟨hu.trans huv,hv⟩ huv))).le
    have hu : paperLog N (N^7) (T/2) ≤ log 2 := by
      refine log_le_log (lt_max_of_lt_left (paper_floor hn).1) (max_le ?_ ?_) <;>
        exact mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _)
    have hl : log (4/(N:ℝ)^8) ≤ paperLog N (N^7) 0 :=
      log_le_log (by positivity) ((paper_floor hn).2.trans (le_max_left _ _))
    rw [log_div (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at hl
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≤ 4)]
  have h2 := h1.reflect (x:=T) (h:=paperLog N (N^7)) (fun u _ => by
    unfold paperLog T;rw [sn_sub hm])
  rw [show T-T/2=T/2 by ring,sub_zero] at h2
  rw [show 16*log N=8*log N+8*log N by ring]
  exact Variation.glue (by positivity) (by linarith) h1 h2

end Mimics.Endpoint

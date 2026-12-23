module
public import Revision.FixedLimit
public import Mimics.RootWidth
@[expose] public section
noncomputable section
open Real Filter Topology
namespace Mimics.Pattern.FixedRadius
set_option maxHeartbeats 1050000
variable {R γ d b : ℝ} {m : ℕ} {g : ℝ → ℝ}

theorem relax (hg : SpanR d g) (he : d ≤ b) : SpanR b g := by
  obtain ⟨f,hf,ht⟩ := hg
  exact ⟨f,hf,fun ξ h => ht ξ (he.trans_lt h)⟩

theorem angle_band (hg : SpanR d g) (hγ : 0 < γ) (hm : 0 < m) :
    SpanR (d + γ/(2*π*m)) (fun x => argument R γ m x*g x) := by
  let b := γ/(π*m)
  have hb : 0 < b := by unfold b;positivity
  have hh := (hg.root_mul hb (-(1/(2*b)))).scale (cos (γ*R/m))⁻¹
  have he (x : ℝ) : Hole.root b (-(1/(2*b))) x = cos (γ*x/m) := by
    rw [Hole.root,show π*(b*(x- -(1/(2*b)))) = γ*x/m+π/2 by
      unfold b;field_simp;ring,sin_add_pi_div_two]
  rw [show γ/(2*π*m) = b/2 by unfold b;ring]
  convert hh using 1
  funext x
  rw [he,argument]; ring

theorem cheb_recurrence (n : ℕ) (x : ℝ) :
    cheb (n+2) x = 2*x*cheb (n+1) x - cheb n x := by
  rw [cheb_step,cheb_step,aux_step]
  ring

theorem poly_band (hg : SpanR d g) (hγ : 0 < γ) (hm : 0 < m) (n : ℕ) :
    SpanR (d + n*(γ/(2*π*m))) (fun x => cheb n (argument R γ m x)*g x) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact hg.scale 1
  | one =>
    simp only [Nat.cast_one,one_mul]
    have he (x : ℝ) : cheb 1 x = x := by simp [cheb,pell]
    simp_rw [he]
    exact angle_band hg hγ hm
  | more n h0 h1 =>
    have hh := (angle_band (R:=R) h1 hγ hm).scale 2
    have he : d + (↑(n+1:ℕ):ℝ)*(γ/(2*π*m))+γ/(2*π*m) =
        d + (↑(n+2:ℕ):ℝ)*(γ/(2*π*m)) := by push_cast;ring
    rw [he] at hh
    have h' := relax h0 (show d+n*(γ/(2*π*m)) ≤ d+(↑(n+2:ℕ):ℝ)*(γ/(2*π*m)) by
      push_cast;linarith [show 0 < γ/(2*π*m) by positivity])
    convert hh.sub h' using 1
    funext x;rw [cheb_recurrence];ring

theorem approximant_band (hg : SpanR d g) (hγ : 0 < γ) (hm : 0 < m) :
    SpanR (d + γ/(2*π)) (fun x => approx R γ m x*g x) := by
  have h := poly_band (R:=R) hg hγ hm m
  rw [show (m:ℝ)*(γ/(2*π*m)) = γ/(2*π) by field_simp] at h
  exact h

theorem squared_band (hg : SpanR d g) (hγ : 0 < γ) (hm : 0 < m) :
    SpanR (d + γ/π) (fun x => approx R γ m x ^ 2*g x) := by
  have h := approximant_band (R:=R) (approximant_band (R:=R) hg hγ hm) hγ hm
  rw [show d+γ/(2*π)+γ/(2*π) = d+γ/π by ring] at h
  simpa only [sq,mul_assoc] using h

end Mimics.Pattern.FixedRadius

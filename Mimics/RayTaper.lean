module
public import Mimics.RayTransform
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1600000
variable {x y a b c d L A w : ℝ}
variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {i j : ℤ}
variable {u v : ℕ → ℝ}

def Rapid (F : ℂ → ℂ) (r : ℝ) := Differentiable ℂ F ∧
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, (1+‖z‖)^k * ‖F z‖ ≤ C * exp (r*|z.im|)

theorem power_coord {g : ℝ → ℂ} (hg : Hole.Width b g) (k : ℕ) :
    Hole.Width b (fun x => (x:ℂ)^k * g x) := by
  induction k with
  | zero => simpa
  | succ k ih => simpa only [pow_succ',mul_assoc] using ih.coord

theorem power_bound {g : ℝ → ℂ} (hb : 0 ≤ b) (hg : Hole.Width b g)
    {F : ℂ → ℂ} (hd : Differentiable ℂ F) (he : ∀ x : ℝ, F x = g x) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖^k * ‖F z‖ ≤ C * exp (2*π*b*|z.im|) := by
  obtain ⟨G,C,hG,hv,hC,hb'⟩ := extend_width hb (power_coord hg k)
  have heq : G = fun z => z^k * F z :=
    analytic_eq hG ((differentiable_id.pow k).mul hd) (fun x => by rw [hv,he])
  refine ⟨C,hC,?_⟩
  intro z
  have hh := hb' z
  rwa [heq,norm_mul,norm_pow] at hh

theorem rapid_width {g : ℝ → ℂ} (hb : 0 ≤ b) (hg : Hole.Width b g) :
    ∃ F, Rapid F (2*π*b) ∧ ∀ x : ℝ, F x = g x := by
  obtain ⟨F,B,hd,he,hB,hb'⟩ := extend_width hb hg
  refine ⟨F,⟨hd,?_⟩,he⟩
  intro k
  obtain ⟨C,hC,hpow⟩ := power_bound hb hg hd he k
  refine ⟨2^k*(B+C),by positivity,?_⟩
  intro z
  rcases le_total ‖z‖ 1 with hz|hz
  · rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      ((hb' z).trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le))
      (norm_nonneg _) (by positivity)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show 1+‖z‖ ≤ 2*‖z‖ by linarith) k) (norm_nonneg _)).trans
  rw [mul_pow,mul_assoc,mul_assoc _ (B+C)]
  exact mul_le_mul_of_nonneg_left ((hpow z).trans
    (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)) (by positivity)

theorem rapid_mul {F G : ℂ → ℂ} (hf : Differentiable ℂ F) (hg : Growth F a)
    (hr : Rapid G b) : Rapid (fun z => F z * G z) (a+b) := by
  obtain ⟨B,l,hB,hh⟩ := hg
  refine ⟨hf.mul hr.1,?_⟩
  intro k
  obtain ⟨C,hC,hv⟩ := hr.2 (k+l)
  refine ⟨B*C,by positivity,?_⟩
  intro z
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hh z)
    (norm_nonneg (G z))) (by positivity : 0 ≤ (1+‖z‖)^k)).trans
  calc
    _ = (B*exp (a*|z.im|)) * ((1+‖z‖)^(k+l) * ‖G z‖) := by rw [pow_add];ring
    _ ≤ (B*exp (a*|z.im|)) * (C * exp (b*|z.im|)) :=
      mul_le_mul_of_nonneg_left (hv z) (by positivity)
    _ = _ := by rw [add_mul,exp_add];ring

def rate (N : ℕ) (ρ : ℝ) := π*density N ρ + 2*π*(1/(200*(N:ℝ)))

theorem complex_localized (hp : (0:ℝ) < N) (h : Good N n K ρ S u v A) :
    ∃ F, Rapid F (rate N ρ) ∧ ∀ x : ℝ, F x = (localized N n K S u v x : ℂ) := by
  have hb : (0:ℝ) < 1/(200*(N:ℝ)) := by positivity
  have hw := Pattern.power_width one_pos hb 0
  simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero,pow_zero,one_mul] at hw
  obtain ⟨G,hg,hv⟩ := rapid_width hb.le hw
  refine ⟨_,rapid_mul h.data.holomorphic (growth h) hg,?_⟩
  intro x
  rw [hv,h.data.real_axis,localized,Complex.ofReal_mul,taper,one_div,inv_mul_eq_div]
end Mimics.Rays

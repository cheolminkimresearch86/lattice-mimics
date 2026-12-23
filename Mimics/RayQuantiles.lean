module
public import Mimics.InnerRound
public import Mimics.PairedRays
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1000000
variable {f g : ℝ → ℝ} {R m a b : ℝ}

structure MassScale (R : ℝ) (f : ℝ → ℝ) (u : ℕ → ℝ) : Prop where
  init : u 0 = R
  above : ∀ k, R ≤ u k
  inc : StrictMono u
  mass : ∀ k, (∫ x in R..u k, f x) = (k:ℝ)

def budget (g : ℝ → ℝ) := ∫ x, ‖g x‖

theorem mass_error (hi : Integrable g) (hab : a ≤ b) (m : ℝ) :
    |(∫ x in a..b, m+g x) - (b-a)*m| ≤ budget g := by
  rw [intervalIntegral.integral_add intervalIntegrable_const hi.intervalIntegrable,
      intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_le_integral hi.norm (Eventually.of_forall fun _ => norm_nonneg _)

theorem ray_scale (hi : Integrable g) (hm : 0 < m)
    (hp : ∀ x > R, 0 < m+g x) :
    ∃ u, MassScale R (fun x => m+g x) u := by
  have hb : 0 ≤ budget g := integral_nonneg fun _ => norm_nonneg _
  have hj : ∀ a b : ℝ, IntervalIntegrable (fun x => m+g x) volume a b :=
    fun _ _ => intervalIntegrable_const.add hi.intervalIntegrable
  have choosePoint (k : ℕ) : ∃ z, R ≤ z ∧ (∫ x in R..z, m+g x) = (k:ℝ) ∧ (k=0 → z=R) := by
    by_cases h : k=0
    · exact ⟨R,le_rfl,by simp [h],by simp⟩
    let T := R+((k:ℝ)+budget g)/m
    have ht : R ≤ T := le_add_of_nonneg_right (by positivity)
    have he : (T-R)*m=(k:ℝ)+budget g := by
      rw [show T-R=((k:ℝ)+budget g)/m by unfold T;ring,div_mul_cancel₀ _ hm.ne']
    have ha := (abs_le.mp (mass_error hi ht m)).1
    obtain ⟨z,hz,hv,_⟩ := mass_point ht (hj _ _) (Nat.cast_nonneg (α:=ℝ) k) (by linarith)
    exact ⟨z,hz.1,hv,fun he => (h he).elim⟩
  choose u hu hw hz using choosePoint
  refine ⟨u,hz 0 rfl,hu,?_,hw⟩
  intro i j hij
  by_contra! h
  have hh : 0 ≤ ∫ x in u j..u i, m+g x := by
    rw [intervalIntegral.integral_of_le h]
    exact setIntegral_nonneg measurableSet_Ioc fun x hx => (hp x ((hu _).trans_lt hx.1)).le
  have he := intervalIntegral.integral_add_adjacent_intervals (hj R (u j)) (hj (u j) (u i))
  rw [hw,hw] at he
  linarith [show (i:ℝ) < j by exact_mod_cast hij]

def odd (u : ℕ → ℝ) (k : ℕ) := u (2*k+1)

theorem displacement (hi : Integrable g) (hm : 0 < m) (hr : 0 < R)
    {u : ℕ → ℝ} (hs : MassScale R (fun x => m+g x) u) (k : ℕ) :
    0 < odd u k ∧ |m*odd u k-(2*k+1:ℝ)| ≤ m*R+budget g := by
  have ha := mass_error hi (hs.above (2*k+1)) m
  rw [hs.mass] at ha
  push_cast at ha
  refine ⟨hr.trans_le (hs.above _),?_⟩
  unfold odd
  rw [abs_le] at ha ⊢
  constructor <;> nlinarith [mul_pos hm hr]

theorem unit_mass {u : ℕ → ℝ} (hu : MassScale R f u)
    (hi : ∀ a b, IntervalIntegrable f volume a b) (k : ℕ) :
    (∫ x in u k..u (k+1), f x) = 1 := by
  have he := intervalIntegral.integral_add_adjacent_intervals (hi R (u k)) (hi (u k) (u (k+1)))
  rw [hu.mass,hu.mass,Nat.cast_succ] at he
  exact add_left_cancel he

variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ}
theorem scales (hm : density N ρ ∈ Set.Ioc (0:ℝ) 1)
    (hp : ExteriorPos N n K ρ S) :
    ∃ (u v : ℕ → ℝ) (A : ℝ),
      MassScale (radius n K) (sigma N n K ρ S) u ∧
      MassScale (radius n K) (fun x => sigma N n K ρ S (-x)) v ∧
      Matched (odd u) (odd v) A := by
  have hi : Integrable (adjustment N n K ρ S) := (zeta_mass (field_bdd ⟨hm.1.le,hm.2⟩ n K S)).1
  have hr := positive_radius n K
  obtain ⟨u,hu⟩ := ray_scale hi hm.1 (R:=radius n K)
    fun x hx => sigma_pos hp (lt_abs.mpr (.inl hx))
  obtain ⟨v,hv⟩ := ray_scale hi.comp_neg hm.1 (R:=radius n K)
    fun x hx => sigma_pos hp (by rwa [abs_neg,abs_of_pos (hr.trans hx)])
  let D := density N ρ * radius n K + max (budget (adjustment N n K ρ S))
    (budget (fun x => adjustment N n K ρ S (-x)))
  have hn : 0 ≤ budget (adjustment N n K ρ S) := integral_nonneg fun _ => norm_nonneg _
  have hd : 0 ≤ D := add_nonneg (mul_nonneg hm.1.le hr.le) (hn.trans (le_max_left _ _))
  refine ⟨u,v,_,hu,hv,medians hm.1 hm.2 hd ?_ ?_⟩
  · intro k
    have h := displacement hi hm.1 hr hu k
    exact ⟨h.1,h.2.trans (add_le_add_right (le_max_left _ _) _)⟩
  · intro k
    have h := displacement hi.comp_neg hm.1 hr hv k
    exact ⟨h.1,h.2.trans (add_le_add_right (le_max_right _ _) _)⟩
end Mimics.Rays

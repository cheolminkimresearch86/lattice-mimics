module
public import Mimics.SevenRows
@[expose] public section
noncomputable section
open Real Set
namespace Mimics.Seven.Sign
set_option maxHeartbeats 1250000
variable {M h x : ℝ} {f g : ℝ → ℝ}

def D (M : ℝ) (f g : ℝ → ℝ) := ∀ x ∈ Ioo 0 M, HasDerivAt f (g x) x
def diff (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x+h)-f x

theorem D.step (hf : D M f g) (hh : 0 < h) :
    D (M-h) (diff h f) (diff h g) := by
  rintro x ⟨hx,hu⟩
  have h1 := hf x ⟨hx,by linarith⟩
  have h2 := (hf (x+h) ⟨by linarith,by linarith⟩).comp x ((hasDerivAt_id' x).add_const h)
  rw [mul_one] at h2
  exact h2.sub h1

theorem D.neg (hf : D M f g) (hh : 0 < h) (hg : ∀ x ∈ Ioo 0 M, g x < 0) :
    ∀ x ∈ Ioo 0 (M-h), diff h f x < 0 := by
  have ha : StrictAntiOn f (Ioo 0 M) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    intro x hx
    have he := interior_subset hx
    rw [(hf x he).deriv]
    exact hg x he
  rintro x ⟨hx,hu⟩
  exact sub_neg.mpr (ha ⟨hx,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith))

def twice (f : ℝ → ℝ) := diff 3 (diff 1 (diff 3 (diff 1 f)))
theorem fourth_difference {u v w : ℝ → ℝ} (h1 : D M f g) (h2 : D M g u)
    (h3 : D M u v) (h4 : D M v w) (hw : ∀ x ∈ Ioo 0 M, w x < 0)
    (hx : 0 < x) (hu : x+8 < M) : twice f x < 0 := by
  have p : (0:ℝ) < 1 := one_pos
  have q : (0:ℝ) < 3 := by norm_num
  have a := h4.neg p hw
  have b := (h3.step p).neg q a
  have c := ((h2.step p).step q).neg p b
  exact (((h1.step p).step q).step p).neg q c x ⟨hx,by linarith⟩

def g0 (c x : ℝ) := log (2*sin (c*x))
def g1 (c x : ℝ) := c*cos (c*x) / sin (c*x)
def g2 (c x : ℝ) := -c^2 / sin (c*x)^2
def g3 (c x : ℝ) := 2*c^3*cos (c*x) / sin (c*x)^3
def g4 (c x : ℝ) := -(2*c^4*(sin (c*x)^2+3*cos (c*x)^2)) / sin (c*x)^4

theorem smooth (c x : ℝ) (hs : 0 < sin (c*x)) :
    HasDerivAt (g0 c) (g1 c x) x ∧ HasDerivAt (g1 c) (g2 c x) x ∧
    HasDerivAt (g2 c) (g3 c x) x ∧ HasDerivAt (g3 c) (g4 c x) x := by
  have a := ((hasDerivAt_id' x).const_mul c).sin
  have b := ((hasDerivAt_id' x).const_mul c).cos
  simp only [mul_one] at a b
  refine ⟨?_,?_,?_,?_⟩
  · have h := (a.const_mul 2).log (by dsimp;positivity)
    convert h using 1
    · rfl
    unfold g1;field_simp
  · have h := (b.const_mul c).div a hs.ne'
    convert h using 1
    · rfl
    unfold g2
    field_simp
    linarith only [congrArg (fun t => c^2*t) (sin_sq_add_cos_sq (c*x))]
  · have h := (hasDerivAt_const x (-c^2)).div (a.pow 2) (by dsimp;positivity)
    convert h using 1
    · rfl
    unfold g3
    simp only [Pi.pow_apply]
    field_simp;ring
  · have h := (b.const_mul (2*c^3)).div (a.pow 3) (by dsimp;positivity)
    convert h using 1
    · rfl
    unfold g4
    simp only [Pi.pow_apply]
    field_simp;ring

theorem sign (hx : 0 < x) (hu : x+8 < M) : twice (g0 (π/M)) x < 0 := by
  have hm : 0 < M := by linarith
  have hh (y : ℝ) (hy : y ∈ Ioo 0 M) : 0 < sin (π/M*y) := by
    apply sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hy.1)
    rw [div_mul_eq_mul_div,div_lt_iff₀ hm]
    exact mul_lt_mul_of_pos_left hy.2 pi_pos
  have h (y) (hy : y ∈ Ioo 0 M) := smooth (π/M) y (hh y hy)
  refine fourth_difference (fun y hy => (h y hy).1) (fun y hy => (h y hy).2.1)
    (fun y hy => (h y hy).2.2.1) (fun y hy => (h y hy).2.2.2) ?_ hx hu
  intro y hy
  have := hh y hy
  unfold g4
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
end Mimics.Seven.Sign

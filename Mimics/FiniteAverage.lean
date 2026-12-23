module

public import Mimics.FiniteMix

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Mimics.Averaging
open Endpoint
set_option maxHeartbeats 1200000

variable {a p q : ℝ} {P : Measure Counts} {f : Counts → ℝ}
variable {D : ℕ → Measure Counts} [∀ i, IsFiniteMeasure (D i)]

def Covers (D : ℕ → Measure Counts) (q : ℝ) (f : Counts → ℝ) :=
  ∀ j : ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (∫ x, f (shift j x) ∂D n) ≤ q + ε

def mid (f : Counts → ℝ) (j : ℤ) (x : Counts) := (f x+f (shift j x))/2

theorem UnitTest.midpoint (h : UnitTest f) (j : ℤ) : UnitTest (mid f j) := by
  refine ⟨(h.cont.add (h.rot j).cont).div_const _,fun x => ?_,fun x => ?_⟩
  · exact div_nonneg (add_nonneg (h.lo x) (h.lo (shift j x))) two_pos.le
  · change (f x+f (shift j x))/2 ≤ 1
    linarith [show f x ≤ 1 from h.hi x,show f (shift j x) ≤ 1 from h.hi (shift j x)]

theorem Covers.midpoint (h : UnitTest f) (hu : Covers D q f) (j : ℤ) :
    Covers D q (mid f j) := by
  intro i ε he
  filter_upwards [hu i ε he, hu (j+i) ε he] with n h1 h2
  have eq (x : Counts) : shift j (shift i x) = shift (j+i) x := by
    funext u
    simp only [shift,add_assoc]
  simp only [mid,eq,integral_div,integral_add ((h.rot i).int (D n)) ((h.rot (j+i)).int (D n))]
  linarith

/-- A finite mean is a convex combination of translates. We choose
successive translates by correlation, allowing an adaptive finite set. -/
theorem squeeze (ha : 0 < a) (hp : Sampled a P) (h : UnitTest f)
    (hu : Covers D q f) (hm : (∫ x, f x ∂P) = p)
    {d : ℝ} (hd : 0 < d) (hs : (∫ x, f x ^ 2 ∂P) ≤ p^2 + d) :
    ∃ g, UnitTest g ∧ Covers D q g ∧ (∫ x, g x ∂P) = p ∧
      (∫ x, g x ^ 2 ∂P) ≤ p^2 + (3/4)*d := by
  let _ := hp.1
  have hc := correlation ha hp h
  rw [hm] at hc
  obtain ⟨j,hj⟩ := (hc.eventually (gt_mem_nhds
    (show p^2 < p^2 + d/2 by linarith))).exists
  refine ⟨mid f j,h.midpoint j,hu.midpoint h j,?_,?_⟩
  · unfold mid
    rw [integral_div,integral_add (h.int P) ((h.rot j).int P),rotate_int hp j f,hm]
    ring
  · have he (x : Counts) : mid f j x ^ 2 =
        (f x ^ 2 + f (shift j x) ^ 2 + 2*(f x * f (shift j x)))/4 := by unfold mid; ring
    have hr := rotate_int hp j (fun x => f x^2)
    simp only [he,integral_div]
    rw [integral_add (show Integrable (fun x => f x^2 + f (shift j x)^2) P from (h.sq.int P).add ((h.rot j).sq.int P))
         (((h.mul (h.rot j)).int P).const_mul 2),
        integral_add (h.sq.int P) ((h.rot j).sq.int P),integral_const_mul,hr]
    linarith

theorem finite_mean (ha : 0 < a) (hp : Sampled a P) (h : UnitTest f)
    (hu : Covers D q f) (hm : (∫ x, f x ∂P) = p) (k : ℕ) :
    ∃ g, UnitTest g ∧ Covers D q g ∧ (∫ x, g x ∂P) = p ∧
      (∫ x, (g x-p)^2 ∂P) ≤ (3/4)^k := by
  let _ := hp.1
  have aux (m : ℕ) : ∃ g, UnitTest g ∧ Covers D q g ∧ (∫ x, g x ∂P) = p ∧
      (∫ x, g x^2 ∂P) ≤ p^2+(3/4)^m := by
    induction m with
    | zero => exact ⟨f,h,hu,hm,by linarith [(h.sq.mean P).2,sq_nonneg p]⟩
    | succ i ih =>
      obtain ⟨g,hg,hc,he,hd⟩ := ih
      rw [pow_succ' ((3:ℝ)/4) i]
      exact squeeze ha hp hg hc he (by positivity) hd
  obtain ⟨g,hg,hc,he,hd⟩ := aux k
  refine ⟨g,hg,hc,he,?_⟩
  simp_rw [sub_sq]
  rw [integral_add ((hg.sq.int P).sub' (((hg.int P).const_mul 2).mul_const p))
       (integrable_const _),integral_sub (hg.sq.int P) (((hg.int P).const_mul 2).mul_const p),
       integral_mul_const,integral_const_mul,integral_const,he,probReal_univ,one_smul]
  linarith

end Mimics.Averaging

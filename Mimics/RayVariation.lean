module
public import Mimics.RayProduct
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1600000
variable {x y a b c d L A w : ℝ}
variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {i j : ℤ}
variable {u v : ℕ → ℝ}

def cap (d x z : ℝ) := max d |x-z|
def test (d x y z : ℝ) := log (cap d x z) - log (cap d y z)
def size (d x y : ℝ) := log (1+|x-y|/d)
theorem cap_pos (hd : 0 < d) (x z : ℝ) : 0 < cap d x z := lt_of_lt_of_le hd (le_max_left _ _)
theorem test_cont (hd : 0 < d) (x y : ℝ) : Continuous (test d x y) := by
  have h (x : ℝ) : Continuous (fun z => log (cap d x z)) :=
    Continuous.log (by unfold cap;fun_prop) (fun z => (cap_pos hd x z).ne')
  exact (h x).sub (h y)

theorem test_bound (hd : 0 < d) (x y t : ℝ) : test d x y t ≤ size d x y := by
  unfold test size
  rw [←Real.log_div (cap_pos hd _ _).ne' (cap_pos hd _ _).ne']
  apply Real.log_le_log (div_pos (cap_pos hd _ _) (cap_pos hd _ _))
  have he : cap d x t ≤ |x-y| + cap d y t := by
    apply max_le
    · exact le_add_of_nonneg_of_le (abs_nonneg _) (le_max_left _ _)
    apply (abs_sub_le x y t).trans
    exact add_le_add le_rfl (le_max_right _ _)
  apply (div_le_div_of_nonneg_right he (cap_pos hd _ _).le).trans
  rw [add_div,div_self (cap_pos hd _ _).ne',add_comm]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) hd (le_max_left _ _))

theorem test_order (hd : 0 < d) (x y a b : ℝ)
    (h : cap d x a * cap d y b ≤ cap d x b * cap d y a) :
    test d x y a ≤ test d x y b := by
  have he := Real.log_le_log (mul_pos (cap_pos hd _ _) (cap_pos hd _ _)) h
  rw [Real.log_mul (cap_pos hd _ _).ne' (cap_pos hd _ _).ne',
      Real.log_mul (cap_pos hd _ _).ne' (cap_pos hd _ _).ne'] at he
  unfold test
  linarith

theorem test_var_ordered (hd : 0 < d) (h : y ≤ x) (hab : a ≤ b) :
    Variation a b (test d x y) (4*size d x y) := by
  let F := test d x y
  let B := size d x y
  let p := min a (y-d)
  let q := max b (x+d)
  have hp : p ≤ y-d := min_le_right _ _
  have hq : x+d ≤ q := le_max_right _ _
  have hmid : y-d ≤ x+d := by linarith
  have h1 : MonotoneOn F (Set.Icc p (y-d)) := by
    intro s hs t ht hst
    apply test_order hd
    have hx (r : ℝ) (hr : r ≤ y-d) (u : ℝ) (hu : y ≤ u) : cap d u r = u-r :=
      by rw [cap,abs_of_nonneg (by linarith : 0 ≤ u-r),max_eq_right (by linarith)]
    rw [hx _ hs.2 _ h,hx _ ht.2 _ le_rfl,hx _ ht.2 _ h,hx _ hs.2 _ le_rfl]
    nlinarith
  have h2 : AntitoneOn F (Set.Icc (y-d) (x+d)) := by
    intro s hs t ht hst
    have hx (r : ℝ) (hr : r ≤ x+d) : cap d x r = max d (x-r) := by
      rw [cap,abs_eq_max_neg,←max_assoc,max_eq_left (by linarith [le_max_left d (x-r)] : -(x-r) ≤ max d (x-r))]
    have hy (r : ℝ) (hr : y-d ≤ r) : cap d y r = max d (r-y) := by
      rw [cap,abs_sub_comm,abs_eq_max_neg,←max_assoc,max_eq_left (by linarith [le_max_left d (r-y)] : -(r-y) ≤ max d (r-y))]
    apply test_order hd
    exact mul_le_mul (by rw [hx _ ht.2,hx _ hs.2];gcongr)
      (by rw [hy _ hs.1,hy _ ht.1];gcongr) (cap_pos hd _ _).le (cap_pos hd _ _).le
  have h3 : MonotoneOn F (Set.Icc (x+d) q) := by
    intro s hs t ht hst
    apply test_order hd
    have hx (r : ℝ) (hr : x+d ≤ r) (u : ℝ) (hu : u ≤ x) : cap d u r = r-u :=
      by rw [cap,abs_sub_comm,abs_of_nonneg (by linarith : 0 ≤ r-u),max_eq_right (by linarith)]
    rw [hx _ hs.1 _ le_rfl,hx _ ht.1 _ h,hx _ ht.1 _ le_rfl,hx _ hs.1 _ h]
    nlinarith
  have lo (t : ℝ) : -B ≤ F t := by
    have he := test_bound hd y x t
    unfold size test at he
    rw [abs_sub_comm y x] at he
    unfold F B test size
    linarith
  have up (t : ℝ) : F t ≤ B := test_bound hd x y t
  have ha : 0 ≤ F p := sub_nonneg.mpr (Real.log_le_log (cap_pos hd _ _) (by
    unfold cap;rw [abs_of_nonneg (by linarith : 0 ≤ y-p),abs_of_nonneg (by linarith : 0 ≤ x-p)]
    gcongr))
  have hb : F q ≤ 0 := sub_nonpos.mpr (Real.log_le_log (cap_pos hd _ _) (by
    unfold cap;rw [abs_of_nonpos (by linarith : x-q ≤ 0),abs_of_nonpos (by linarith : y-q ≤ 0)]
    gcongr))
  have hl : Variation p (y-d) F B := by
    refine ⟨F,fun s t h0 hst ht => ?_,by linarith [up (y-d)]⟩
    exact (abs_of_nonneg (sub_nonneg.mpr (h1 ⟨h0,hst.trans ht⟩ ⟨h0.trans hst,ht⟩ hst))).le
  have hc : Variation (y-d) (x+d) F (2*B) := by
    refine ⟨fun t => -F t,fun s t h0 hst ht => ?_,by linarith [up (y-d),lo (x+d)]⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (h2 ⟨h0,hst.trans ht⟩ ⟨h0.trans hst,ht⟩ hst))]
    linarith
  have hr : Variation (x+d) q F B := by
    refine ⟨F,fun s t h0 hst ht => ?_,by linarith [lo (x+d)]⟩
    exact (abs_of_nonneg (sub_nonneg.mpr (h3 ⟨h0,hst.trans ht⟩ ⟨h0.trans hst,ht⟩ hst))).le
  have he := Variation.glue (hp.trans hmid) hq (Variation.glue hp hmid hl hc) hr
  rw [show B+2*B+B = 4*B by ring] at he
  exact he.slice (min_le_left _ _) hab (le_max_left _ _)

theorem test_var (hd : 0 < d) (x y : ℝ) (hab : a ≤ b) :
    Variation a b (test d x y) (4*size d x y) := by
  rcases le_total y x with h|h
  · exact test_var_ordered hd h hab
  obtain ⟨g,hg,hv⟩ := test_var_ordered hd h hab
  refine ⟨g,?_,by unfold size at *;rwa [abs_sub_comm x y]⟩
  intro u v hu hvw hw
  rw [show test d x y v-test d x y u = test d y x u-test d y x v by unfold test;ring,abs_sub_comm]
  exact hg _ _ hu hvw hw
end Mimics.Rays

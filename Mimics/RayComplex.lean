module
public import Mimics.RayPoisson
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1600000
variable {x y a b c d L A w : ℝ}
variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {i j : ℤ}
variable {u v : ℕ → ℝ}

def guide (z : ℂ) (y t : ℝ) := test 1 z.re y t + liftLog z.re |z.im| t
def weight (z : ℂ) (y : ℝ) := size 1 z.re y + log (1+|z.im|)

theorem guide_cont (z : ℂ) (y : ℝ) : Continuous (guide z y) :=
  (test_cont one_pos _ _).add (lift_cont _ _)

theorem guide_bound (z : ℂ) (y t : ℝ) : |guide z y t| ≤ weight z y := by
  have hb := test_bound one_pos y z.re t
  have h0 := lift_range z.re |z.im| t
  rw [abs_abs] at h0
  have ht := test_bound one_pos z.re y t
  have hv : test 1 y z.re t = -test 1 z.re y t := by unfold test;ring
  have he : size 1 y z.re = size 1 z.re y := by unfold size;rw [abs_sub_comm]
  rw [hv,he] at hb
  unfold weight guide
  rw [abs_le]
  constructor <;> linarith

theorem guide_var (hab : a ≤ b) (z : ℂ) (y : ℝ) :
    Variation a b (guide z y) (4*weight z y) := by
  obtain ⟨g,hg,he⟩ := test_var one_pos z.re y hab
  obtain ⟨f,hf,hv⟩ := lift_var hab z.re |z.im|
  rw [abs_abs] at hv
  refine ⟨fun r => g r+f r,?_,by unfold weight;linarith [log_nonneg (show 1 ≤ 1+|z.im| by simp)]⟩
  intro s t hs hh ht
  unfold guide
  rw [add_sub_add_comm,add_sub_add_comm (g t)]
  exact (abs_add_le _ _).trans (add_le_add (hg s t hs hh ht) (hf s t hs hh ht))

theorem guide_factor (z : ℂ) (y r : ℝ) (h : 1 ≤ |y-r|) :
    ‖z-(r:ℂ)‖ ≤ |y-r| * exp (guide z y r) := by
  have ha := cap_pos one_pos z.re r
  have hh := cap_pos one_pos y r
  have ht : cap 1 y r = |y-r| := max_eq_right h
  rw [guide,exp_add,test,exp_sub,exp_log ha,exp_log hh,ht,←mul_assoc,
    mul_div_cancel₀ _ (by linarith : |y-r| ≠ 0)]
  apply le_of_sq_le_sq _ (by positivity)
  have he : exp (liftLog z.re |z.im| r) ^ 2 = 1+(|z.im|/cap 1 z.re r)^2 := by
    rw [sq,←exp_add,liftLog,add_halves,exp_log (by positivity)]
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,sub_zero,mul_pow,he,div_pow,sq_abs]
  have hq : (z.re-r)^2 ≤ cap 1 z.re r ^ 2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
  rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity : cap 1 z.re r ^ 2 ≠ 0)]
  linarith

def cpoly (Z : List ℝ) (z : ℂ) := (Z.map fun s : ℝ => z-(s:ℂ)).prod

theorem guide_list (z : ℂ) (Z : List ℝ) (hy : ∀ r ∈ Z, 1 ≤ |y-r|) :
    ‖cpoly Z z‖ ≤ |innerPoly Z y| * exp (evalRoots Z (guide z y)) := by
  induction Z with
  | nil => simp [cpoly,innerPoly,evalRoots]
  | cons s Z ih =>
    have hw := guide_factor z y s (hy s List.mem_cons_self)
    have h := ih fun r hr => hy r (List.mem_cons_of_mem _ hr)
    change ‖(z-(s:ℂ))*cpoly Z z‖ ≤ |(y-s)*innerPoly Z y| *
      exp (guide z y s + evalRoots Z (guide z y))
    rw [norm_mul,abs_mul,exp_add,mul_mul_mul_comm]
    exact mul_le_mul hw h (norm_nonneg _) (by positivity)

def denom (u v : ℕ → ℝ) (l : ℕ) := (∏ j ∈ range l, odd u j * odd v j)^2

def finite (n K : ℕ) (S : Finset ℤ) (u v : ℕ → ℝ) (z : ℂ) (l : ℕ) :=
  cpoly (rootsInside n K S) z *
    (∏ j ∈ range l, (1-z/(odd u j:ℂ))*(1+z/(odd v j:ℂ)))^2

theorem finite_real (n K : ℕ) (S : Finset ℤ) (u v : ℕ → ℝ) (x : ℝ) (l : ℕ) :
    finite n K S u v x l = (partialLine n K S u v x l : ℂ) := by
  have he (Z : List ℝ) : cpoly Z (x:ℂ) = (innerPoly Z x : ℂ) := by
    induction Z with
    | nil => simp [cpoly,innerPoly]
    | cons s Z ih =>
      change ((x:ℂ)-(s:ℂ))*cpoly Z x = ((↑((x-s)*innerPoly Z x)):ℂ)
      rw [ih];push_cast;rfl
  rw [finite,partialLine,he];push_cast;rfl

theorem normalize_complex (n K : ℕ) (S : Finset ℤ) {A : ℝ} (h : Matched (odd u) (odd v) A)
    (k : ℕ) (z : ℂ) :
    cpoly (truncation n K S u v k) z = (denom u v k:ℂ) * finite n K S u v z k := by
  induction k with
  | zero => simp [truncation,leftRoots,rightRoots,finite,denom]
  | succ k ih =>
    have hx : (odd u k:ℂ) ≠ 0 := by exact_mod_cast (h.pos k).1.ne'
    have hy : (odd v k:ℂ) ≠ 0 := by exact_mod_cast (h.pos k).2.ne'
    have hm : cpoly (truncation n K S u v (k+1)) z =
        (z+odd v k)^2 * cpoly (truncation n K S u v k) z * (z-odd u k)^2 := by
      simp only [truncation,left_step,right_step,cpoly,List.map_append,List.prod_append,
        List.map_replicate,List.prod_replicate,Complex.ofReal_neg]
      ring
    rw [hm,ih,finite,finite,denom,denom,prod_range_succ,prod_range_succ]
    push_cast
    field_simp
    ring

theorem finite_le (hs : S ⊆ Pattern.win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    {A : ℝ} (h : RayData N n K ρ S u v A) (hi : i ∈ S) (z : ℂ) (k : ℕ) :
    ‖finite n K S u v z k‖ ≤ |partialLine n K S u v i k| *
        exp (evalRoots (truncation n K S u v k) (guide z i)) := by
  have hh := guide_list z _ (ray_distance h hs ht hk hi k)
  have hd : 0 < denom u v k := pow_pos
    (prod_pos fun j _ => mul_pos (h.matched.pos j).1 (h.matched.pos j).2) _
  have he := normalize_complex n K S h.matched k (i:ℝ)
  have h0 (Z : List ℝ) : cpoly Z ((i:ℝ):ℂ) = (innerPoly Z i : ℂ) := by
    induction Z with
    | nil => simp [cpoly,innerPoly]
    | cons s Z ih =>
      change (((i:ℝ):ℂ)-(s:ℂ))*cpoly Z (i:ℝ) = ((↑(((i:ℝ)-s)*innerPoly Z i)):ℂ)
      rw [ih];push_cast;rfl
  rw [h0,finite_real,←Complex.ofReal_mul,Complex.ofReal_inj] at he
  rw [he,abs_mul,abs_of_pos hd,normalize_complex n K S h.matched k z,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,mul_assoc] at hh
  exact le_of_mul_le_mul_left hh hd
end Mimics.Rays

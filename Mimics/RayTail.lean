module
public import Mimics.RayRatio
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1600000
variable {x y a b c d L A w : ℝ}
variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {i j : ℤ}
variable {u v : ℕ → ℝ}

open Work2 Work2.Cutoffs

def taper (N : ℕ) (x : ℝ) := chi (x/(200*(N:ℝ)))
def scale (N : ℕ) (x : ℝ) := 1 + |x|/(N:ℝ)
theorem positive_scale (N : ℕ) (x : ℝ) : 0 < scale N x := by unfold scale;positivity

theorem taper_low (hN : 0 < (N:ℝ)) (hn : n ≤ 2*N) (hi : i ∈ Pattern.win n) :
    1/2 ≤ taper N i := by
  have hb : |(i:ℝ)| ≤ 2*N := (window_abs hi).trans (by exact_mod_cast hn)
  rw [taper,show (i:ℝ)/(200*N) = (i/(2*N:ℝ))/100 by ring]
  apply Pattern.chi_core
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2*N)]
  exact (div_le_one (by positivity)).mpr hb

theorem taper_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < (N:ℝ) →
    ∀ x, taper N x * scale N x ^ 10 ≤ C := by
  let B := SchwartzMap.seminorm ℝ 10 0 chiTest
  have hb : 0 ≤ B := apply_nonneg _ _
  refine ⟨201^10*(B+1),by positivity,?_⟩
  intro N hN x
  let t := x/(200*(N:ℝ))
  have ht : scale N x = 1+200*|t| := by
    unfold scale t
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<200*N)]
    field_simp
  have he : taper N x = chi t := rfl
  rw [he,ht]
  have hpos := chi_nonneg t
  rcases le_total |t| 1 with hh|hh
  · exact mul_le_mul (chi_le_one _) (pow_le_pow_left₀ (by positivity)
      (show 1+200*|t| ≤ (201:ℝ) by linarith) 10) (by positivity) zero_le_one |>.trans
      (by rw [one_mul];nlinarith)
  have hv : |t|^10 * chi t ≤ B := by
    have h := chiTest.norm_pow_mul_le_seminorm ℝ 10 t
    rw [chiTest_apply,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hpos] at h
    exact h
  calc
    _ ≤ chi t * (201*|t|)^10 := by gcongr;linarith
    _ = 201^10 * (|t|^10 * chi t) := by ring
    _ ≤ _ := by gcongr;linarith

theorem radial_size (hN : (16:ℝ) ≤ N) (hn : n ≤ 2*N) (hi : i ∈ Pattern.win n)
    (x : ℝ) : 1+|x-i|/width N ≤ 5*(N:ℝ)^2 * scale N x := by
  have hp : 0 < (N:ℝ) := by linarith
  have hb : |(i:ℝ)| ≤ 2*N := (window_abs hi).trans (by exact_mod_cast hn)
  unfold width scale
  rw [div_div_eq_mul_div,div_one]
  calc
    _ ≤ 1+(|x|+2*(N:ℝ))*(2*N) := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add le_rfl hb)) (by positivity)
    _ ≤ 5*(N:ℝ)^2 + 5*N*|x| := by nlinarith [abs_nonneg x]
    _ = _ := by field_simp

theorem exterior (hN : (16:ℝ) ≤ N) (hn : n ≤ 2*N) (hK : K < N)
    (hm : density N ρ ∈ Set.Ioc (0:ℝ) 1) (hs : S ⊆ Pattern.win n)
    (ht : S.Nonempty) (hk : 2 ≤ K) {A : ℝ} (h : RayData N n K ρ S u v A)
    (hi : i ∈ S) (hgain : 75*log N ≤ potential (radius n K) (field N n K ρ S) i)
    (j : ℤ) (hj : j ∉ Pattern.win n) :
    let P := line (rootsInside n K S) (odd u) (odd v)
    P j ≤ P i * (exp 32 * 5^4 * scale N j ^ 4 / (N:ℝ)^67) := by
  intro P
  have h0 : 0 < (N:ℝ) := by linarith
  have h1 : 0 < P i := h.hit i hi
  rcases exterior_cases j n K with hj'|hj'
  · have he : P j = 0 := h.miss j hj' (fun hv => hj (hs hv))
    rw [he];positivity
  have he := (field_bounds hn hK ⟨hm.1.le,hm.2⟩ S).2.2.2.2.2 j (by linarith)
  have hr := real_ratio hN hn hK hm hs ht hk h hi j
  dsimp only at hr
  rw [he] at hr
  apply hr.trans
  apply mul_le_mul_of_nonneg_left _ h1.le
  have hd : 0 < width N := by unfold width;positivity
  have hmax := radial_size hN hn (hs hi) j
  let X := 1+|(j:ℝ)-i|/width N
  have hx : 0 < X := by unfold X;positivity
  calc
    _ ≤ exp (32 + 4*log X - 75*log N) := by
      apply exp_le_exp.mpr
      unfold X size;linarith
    _ = exp 32 * X^4 / (N:ℝ)^75 := by
      rw [exp_sub,exp_add,show 4*log X = (4:ℕ)*log X by norm_num,
        show 75*log N = (75:ℕ)*log N by norm_num,exp_nat_mul,exp_nat_mul,exp_log hx,exp_log h0]
    _ ≤ exp 32 * (5*(N:ℝ)^2*scale N j)^4 / (N:ℝ)^75 := by gcongr
    _ = _ := by field_simp
end Mimics.Rays

module

public import Mimics.CutDrift

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Filter
open scoped Classical
variable {N M L n : ℕ} {H p c k : ℝ}

theorem pr_bound {α ι : Type} [Fintype α] {w : α → ℝ} (hw : Law w)
    (s : Finset ι) (A : ι → α → Prop) (v : ι → ℝ) (h : ∀ i ∈ s, Pr w (A i) ≤ v i)
    {B : α → Prop} (hb : ∀ x, B x → ∃ i ∈ s, A i x) :
    Pr w B ≤ ∑ i ∈ s, v i :=
  (monoPr hw hb).trans ((unionPr hw s A).trans (sum_le_sum h))

theorem stock_tail {h : Size N M} {hl : L ≤ M} (hs : 4096 ≤ √(N:ℝ))
    (hk : 0 < k) (ht : Stock h hl p c k) :
    Pr (exposure h hl).w (fun z => ¬ Rich h hl p z c) ≤
      (4*(N:ℝ)+2)^2 * (5*exp (-k*(√(N:ℝ)/2))) := by
  let s := range (4*N+2)
  let F := fun (i : ℕ × ℕ) z => √(N:ℝ)/2 ≤ i.2 ∧ i.1+i.2 ≤ 4*N+1 ∧
    supply (slot h i.1 i.2) p ((exposure h hl).p z) < c*i.2
  let v := 5*exp (-k*(√(N:ℝ)/2))
  have he : (4*(N:ℝ)+2)^2 * v = ∑ _ ∈ s ×ˢ s, v := by simp [s,sq]
  rw [he]
  apply pr_bound (exposure h hl).hw _ F
  · rintro ⟨r,l⟩ _
    by_cases ha : √(N:ℝ)/2 ≤ l ∧ r+l ≤ 4*N+1
    · have hl' : 2048 ≤ l := by exact_mod_cast (show (2048:ℝ) ≤ l by linarith [ha.1])
      refine (monoPr (exposure h hl).hw (fun _ hh => hh.2.2)).trans
        ((ht r l hl' ha.2).trans ?_)
      exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha.1 (by linarith))) (by norm_num)
    · have hz (z) : ¬F (r,l) z := fun hx => ha ⟨hx.1,hx.2.1⟩
      simp only [Pr,hz,↓reduceIte,constE (exposure h hl).hw]
      unfold v;positivity
  · intro z hz
    unfold Rich at hz;push Not at hz
    obtain ⟨r,l,ha,hb,hc⟩ := hz
    exact ⟨(r,l),by simp [s];omega,ha,hb,hc⟩

theorem small_stock (hk : 0 < k) : ∀ᶠ N : ℕ in atTop,
    4096 ≤ √(N:ℝ) ∧ (4*(N:ℝ)+2)^2 * (5*exp (-k*(√(N:ℝ)/2))) ≤ 1/4 := by
  have ht : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 4096),
    ht.eventually (eventually_ge_atTop (3000000/k^5)),eventually_ge_atTop 1] with N h1 h2 hn
  refine ⟨h1,?_⟩
  have hu : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn' : (0:ℝ) < N := by positivity
  rw [neg_mul,exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h3 := pow_div_factorial_le_exp _ (show 0 ≤ k*(√(N:ℝ)/2) by positivity) 5
  norm_num [Nat.factorial] at h3
  rw [div_le_iff₀ (by positivity)] at h2
  have hh : √(N:ℝ)^5 = √(N:ℝ)*N^2 := by
    rw [show 5=1+2*2 by decide,pow_add,pow_mul,sq_sqrt (Nat.cast_nonneg N),pow_one]
  rw [mul_pow,div_pow,hh] at h3
  nlinarith only [h3,mul_le_mul_of_nonneg_right h2 (sq_nonneg (N:ℝ)),
    show (4*(N:ℝ)+2)^2 ≤ 36*N^2 by nlinarith, sq_nonneg (N:ℝ)]

theorem drift_good (hp : 0 < p) (hc : 0 < c) (hk : 0 < k) :
    ∀ᶠ N : ℕ in atTop, ∀ M L n, ∀ h : Size N M, ∀ hl : L ≤ M, Stock h hl p c k →
    ∀ H, Large N n H →
    Pr (distAt h hl n H p) (fun x => ¬ Gain N n H (c*p^2/256) (signal h hl n H p x.1)) ≤ 1/4 := by
  filter_upwards [small_stock hk] with N hN
  intro M L n h hl ht H hn
  let F := fun z => ind (¬ Rich h hl p z c)
  have he := fixed_exposure (exposure h hl) (tiltAt h hl n H p)
    (fun z i => (tilt_range h hl n H p hn z i).1) F
  have hx : Pr (distAt h hl n H p) (fun x => ¬ Rich h hl p x.1 c) ≤ 1/4 :=
    he.le.trans ((stock_tail hN.1 hk ht).trans hN.2)
  exact (monoPr (tilts h hl n H p hn) (fun x he hg => he
    (gain_of_rich hp hn (by linarith [hN.1]) hg hc))).trans hx

end Mimics.Cuts

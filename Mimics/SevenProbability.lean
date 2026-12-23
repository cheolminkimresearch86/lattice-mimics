module
public import Mimics.SevenSignal

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts
set_option maxHeartbeats 1200000
open Filter
open scoped Classical
variable {N M L n : ℕ} {H p c k : ℝ}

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

variable {D N M L n i : ℕ} {p H ρ : ℝ}
theorem fluct_law (h : Size N M) (hl : L ≤ M) (he : M%2 = 0) (hn : Large N n H)
    (hb : |Cuts.rate M L-ρ| * N ≤ 1) (p : ℝ) :
    Fluct N (len n) (distAt h hl n H p) (errorAt h hl n H p ρ) := by
  have := hn.upper; have := h.large; have := h.wide
  refine ⟨tilts _ _ _ _ _ hn,by unfold len;omega,by unfold len;omega,?_⟩
  intro w hw hv ht u hu
  refine le_trans ?_ (lemma_7_3 (exposure h hl) (tiltAt h hl n H p) (first N n)
    (footprint h n) (by omega) he hl (by unfold len;omega)
    (fun z i => (tilt_range h hl n H p hn z i).1)
    (fun _ => pair_disjoint (grid h) _ _) hw ρ hu)
  apply monoPr (tilts _ _ _ _ _ hn)
  intro x hx
  unfold errorAt at hx
  exact lt_of_le_of_lt (by linarith only [hv,hb,
    mul_le_mul_of_nonneg_left ht (abs_nonneg (Cuts.rate M L-ρ))]) hx

theorem one_cut (h : Size N M) (hl : L ≤ M) (he : M%2 = 0) (hn : Large N n H)
    (hb : |Cuts.rate M L-ρ| * N ≤ 1) (hp : 0 < p)
    (hd : Pr (distAt h hl n H p) (fun x => ¬ Gain N n H c (signal h hl n H p x.1)) ≤ 1/4) :
    1/2 ≤ Pr (distAt h hl n H p) (fun x =>
      Admits N H ρ c 10000 (new (exposure h hl) x)) := by
  apply on_support (tilts h hl n H p hn) _ _ _ hd (simultaneous (fluct_law h hl he hn hb p))
  intro x hx hr hs
  exact ⟨n,hn.lower,hn.upper,signal h hl n H p x.1,errorAt h hl n H p ρ x,hr,hs,
    tilted_change h hl n H p hp hn x hx ρ⟩


end Mimics.Seven

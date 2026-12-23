module
public import Mimics.RaySign
public import Mimics.Classification110
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint Scalar Pattern
set_option maxHeartbeats 1200000

variable {p q : ℕ → ℝ} {A : ℝ} {Z : List ℝ}
def line (Z : List ℝ) (p q : ℕ → ℝ) (x : ℝ) : ℝ :=
  innerPoly Z x * (rootProduct p q x).re ^ 2

def extension (Z : List ℝ) (p q : ℕ → ℝ) (z : ℂ) :=
  (Z.map fun s : ℝ => z - (s:ℂ)).prod * (rootProduct p q z)^2

theorem real_limit (h : Matched p q A) (x : ℝ) :
    Tendsto (fun l => ∏ k ∈ range l, (1-x/p k)*(1+x/q k))
      atTop (𝓝 (rootProduct p q x).re) ∧ (rootProduct p q x).im = 0 := by
  have he (l : ℕ) :
      (∏ k ∈ range l, (1-(x:ℂ)/(p k:ℂ))*(1+(x:ℂ)/(q k:ℂ))) =
      ((∏ k ∈ range l, (1-x/p k)*(1+x/q k) : ℝ) : ℂ) := by push_cast;rfl
  have ht := limit h (x:ℂ)
  simp_rw [he] at ht
  constructor
  · simpa only [Function.comp_def,Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp ht
  · have hi := (Complex.continuous_im.tendsto _).comp ht
    simp only [Function.comp_def,Complex.ofReal_im] at hi
    exact tendsto_nhds_unique hi tendsto_const_nhds

theorem extend (h : Matched p q A) (Z : List ℝ) :
    Differentiable ℂ (extension Z p q) ∧ ∀ x : ℝ, extension Z p q x = (line Z p q x : ℂ) := by
  have he (z : ℂ) :
      (Z.map fun s : ℝ => z - (s:ℂ)).prod = ∏ j, (z-(Z.get j:ℂ)) := by
    have h0 := List.map_ofFn (f:=Z.get) (g:=fun s => z-(s:ℂ))
    rw [List.ofFn_get] at h0
    rw [h0,List.prod_ofFn];rfl
  constructor
  · unfold extension
    simp_rw [he]
    exact entire_mask h Z.length Z.get
  intro x
  have hh : ((rootProduct p q x).re:ℂ) = rootProduct p q x :=
    Complex.ext rfl (by rw [Complex.ofReal_im,(real_limit h x).2])
  have h0 : (Z.map fun s : ℝ => (x:ℂ)-(s:ℂ)).prod = (innerPoly Z x : ℂ) := by
    clear he
    induction Z with
    | nil => simp [innerPoly]
    | cons z l ih =>
      simp only [List.map_cons,List.prod_cons,innerPoly] at ih ⊢
      rw [ih];push_cast;rfl
  rw [extension,h0,line,Complex.ofReal_mul,Complex.ofReal_pow,hh]

theorem partial_limit (h : Matched p q A) (Z : List ℝ) (x : ℝ) :
    Tendsto (fun l => innerPoly Z x * (∏ k ∈ range l, (1-x/p k)*(1+x/q k))^2)
      atTop (𝓝 (line Z p q x)) := tendsto_const_nhds.mul ((real_limit h x).1.pow 2)

variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {u v : ℕ → ℝ}

theorem line_positive (hs : S ⊆ win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    (h : Matched p q A) (hp : ∀ j, Endpoint.radius n K ≤ p j) (hq : ∀ j, Endpoint.radius n K ≤ q j)
    (i : ℤ) (hi : i ∈ S) : 0 < line (rootsInside n K S) p q i := by
  apply mul_pos (inner_hit hs ht hk hi)
  apply sq_pos_of_ne_zero
  have h0 := abs_le.mp (window_abs (hs hi))
  have h1 : (n:ℝ) < Endpoint.radius n K := by unfold Endpoint.radius;linarith [Nat.cast_nonneg (α:=ℝ) K]
  have ha (j : ℕ) : ((i:ℝ):ℂ) ≠ (p j:ℂ) :=
    fun e => (h0.2.trans_lt (h1.trans_le (hp j))).ne (Complex.ofReal_inj.mp e)
  have hb (j : ℕ) : ((i:ℝ):ℂ) ≠ -(q j:ℂ) := by
    rw [← Complex.ofReal_neg,Ne,Complex.ofReal_inj]
    linarith [hq j]
  intro he
  exact nonzero h i ha hb (Complex.ext he (real_limit h i).2)

structure RayData (N n K : ℕ) (ρ : ℝ) (S : Finset ℤ) (u v : ℕ → ℝ) (A : ℝ) : Prop where
  right : MassScale (Endpoint.radius n K) (sigma N n K ρ S) u
  left : MassScale (Endpoint.radius n K) (fun x => sigma N n K ρ S (-x)) v
  matched : Matched (odd u) (odd v) A
  discrepancy : ∀ k, Rounded (-v (2*k)) (u (2*k)) (sigma N n K ρ S) (truncation n K S u v k)
  holomorphic : Differentiable ℂ (extension (rootsInside n K S) (odd u) (odd v))
  real_axis : ∀ x : ℝ, extension (rootsInside n K S) (odd u) (odd v) x =
    (line (rootsInside n K S) (odd u) (odd v) x : ℂ)
  nn : ∀ j : ℤ, 0 ≤ line (rootsInside n K S) (odd u) (odd v) j
  hit : ∀ i ∈ S, 0 < line (rootsInside n K S) (odd u) (odd v) i
  miss : ∀ i : ℤ, |(i:ℝ)| ≤ (n:ℝ)+K → i ∉ S → line (rootsInside n K S) (odd u) (odd v) i = 0

theorem ray_data (hs : S ⊆ win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    (hm : density N ρ ∈ Set.Ioc (0:ℝ) 1) (hp : ExteriorPos N n K ρ S) :
    ∃ u v A, RayData N n K ρ S u v A := by
  obtain ⟨u,v,A,hu,hv,hm'⟩ := scales hm hp
  have he := extend hm' (rootsInside n K S)
  refine ⟨u,v,A,hu,hv,hm',ray_discrepancy ⟨hm.1.le,hm.2⟩ hp hu hv,he.1,he.2,
    fun j => mul_nonneg (inside_sign hs ht hk j) (sq_nonneg _),
    line_positive hs ht hk hm' (fun _ => hu.above _) (fun _ => hv.above _),?_⟩
  intro i hi hj
  rw [line,inner_miss hs ht hk hi hj,zero_mul]

variable {a : ℝ} {P : Measure Counts}
theorem ray_windows (ha : a ∈ Set.Ioo (0:ℝ) 1) (hP : Sampled a P) (L : ℝ) :
    ∃ (c C : ℝ) (K : ℕ) (H : ℝ), 0<c ∧ 0<C ∧ 2 ≤ K ∧ 1 ≤ H ∧ ∀ᶠ N : ℕ in atTop,
      exp (-4*H^2)/12 ≤ P.real (rawUnion (dyadicFamily N H (rho P) c C) N) ∧ K < N ∧
      ∀ n ∈ Icc N (2*N), ∀ S ∈ dyadicFamily N H (rho P) c C n,
        S ⊆ win n ∧ S.Nonempty ∧
        (∀ i ∈ S, L*log N ≤ potential (Endpoint.radius n K) (field N n K (rho P) S) i) ∧
        ∃ u v A, RayData N n K (rho P) S u v A := by
  obtain ⟨c,C,hc,hC,hu⟩ := dyadic_union_seven ha hP
  have hr : rho P ∈ Set.Ico (0:ℝ) 1 := ⟨(Gaps.rho_pos ha hP).le,(Gaps.rho_lt ha hP).trans ha.2⟩
  obtain ⟨K,hK,H,hH,hh⟩ := prescribed_gain_dyadic hr hc hC L
  refine ⟨c,C,K,H,hc,hC,hK,hH,?_⟩
  filter_upwards [hu H hH,hh,gain_ready K H hr,density_eventually hr.2] with N h1 h h0 h2
  refine ⟨h1,h0.1,?_⟩
  intro n hn S hS
  have hs := dyadic_family_iff.mp hS
  obtain ⟨hp,hl⟩ := h n hn S hs
  exact ⟨hs.1,hs.2.1,hl,ray_data hs.1 hs.2.1 hK
    ⟨by linarith [hr.2],h0.2.2.2.2⟩ hp⟩
end Mimics.Rays

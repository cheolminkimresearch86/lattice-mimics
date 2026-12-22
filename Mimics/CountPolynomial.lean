module

public import Mimics.CountWeak
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Stability
set_option maxHeartbeats 800000

variable {μ : ℕ → Law} {ν : Law} {f g : Counts → ℝ}

def Regular (μ : ℕ → Law) (f : Counts → ℝ) : Prop :=
  Continuous f ∧ ∀ r : ℕ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
    Integrable (fun N => |f N| ^ r) (μ i : Measure Counts) ∧
      (∫ N, |f N| ^ r ∂(μ i : Measure Counts)) ≤ C

theorem regular_const (μ : ℕ → Law) (c : ℝ) : Regular μ (fun _ => c) := by
  refine ⟨continuous_const,fun r _ => ⟨|c|^r,by positivity,Eventually.of_forall fun i => ?_⟩⟩
  exact ⟨integrable_const _,by simp⟩

theorem regular_site (h : Bounds μ) (j : ℤ) : Regular μ (fun N => (N j:ℝ)) := by
  refine ⟨(continuous_of_discreteTopology (f:=fun n : ℕ => (n:ℝ))).comp
    (continuous_apply j),fun r hr => ?_⟩
  obtain ⟨C,hc,hu⟩ := h r hr
  exact ⟨C,hc,hu.mono fun i hi => by simpa using hi j⟩

theorem regular_join (hf : Regular μ f) (hg : Regular μ g) {w : Counts → ℝ}
    (hw : Continuous w) (r s : ℕ) (hs : 0 < s) {K : ℝ} (hk : 0 ≤ K)
    (hle : ∀ N, |w N|^r ≤ K*(|f N|^s + |g N|^s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
    Integrable (fun N => |w N| ^ r) (μ i : Measure Counts) ∧
      (∫ N, |w N| ^ r ∂(μ i : Measure Counts)) ≤ C := by
  obtain ⟨A,ha,hA⟩ := hf.2 s hs
  obtain ⟨B,hb,hB⟩ := hg.2 s hs
  refine ⟨K*(A+B),by positivity,?_⟩
  filter_upwards [hA,hB] with i hi hj
  have h := (hi.1.add hj.1).const_mul K
  have hx : Integrable (fun N => |w N| ^ r) (μ i : Measure Counts) := by
    refine h.mono' (hw.abs.pow _).aestronglyMeasurable (ae_of_all _ fun N => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle N
  refine ⟨hx,(integral_mono hx h hle).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add hi.1 hj.1]
  exact mul_le_mul_of_nonneg_left (add_le_add hi.2 hj.2) hk

theorem regular_add (hf : Regular μ f) (hg : Regular μ g) :
    Regular μ (fun N => f N + g N) := by
  have h := hf.1.add hg.1
  refine ⟨h,fun r hr => regular_join hf hg h r r hr (K:=2^r) (by positivity) ?_⟩
  intro N
  change |f N + g N|^r ≤ _
  rcases le_total |f N| |g N| with hh|hh
  · refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans
      (show |f N| + |g N| ≤ 2 * |g N| by linarith)) r).trans ?_
    rw [mul_pow]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  · refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans
      (show |f N| + |g N| ≤ 2 * |f N| by linarith)) r).trans ?_
    rw [mul_pow]
    gcongr
    exact le_add_of_nonneg_right (by positivity)

theorem regular_mul (hf : Regular μ f) (hg : Regular μ g) :
    Regular μ (fun N => f N * g N) := by
  have h := hf.1.mul hg.1
  refine ⟨h,fun r hr => regular_join hf hg h r (r*2) (by omega) (K:=1) zero_le_one ?_⟩
  intro N
  change |f N * g N|^r ≤ _
  rw [abs_mul,mul_pow,one_mul,pow_mul,pow_mul]
  nlinarith [sq_nonneg (|f N|^r - |g N|^r),sq_nonneg (|f N|^r),sq_nonneg (|g N|^r)]

def value {ι : Type} (u : ι → ℤ) (p : MvPolynomial ι ℝ) := fun N : Counts =>
  MvPolynomial.eval (fun i => (N (u i):ℝ)) p

theorem regular_polynomial {ι : Type} (h : Bounds μ) (u : ι → ℤ) (p : MvPolynomial ι ℝ) :
    Regular μ (value u p) := by
  unfold value
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using regular_const μ c
  | add p q ih jh => simpa only [map_add] using regular_add ih jh
  | mul_X p j ih =>
    simpa only [map_mul,MvPolynomial.eval_X] using regular_mul ih (regular_site h (u j))

theorem regular_limit (ht : Tendsto μ atTop (𝓝 ν)) (hf : Regular μ f) :
    Tendsto (fun n => ∫ N, f N ∂(μ n : Measure Counts)) atTop
      (𝓝 (∫ N, f N ∂(ν : Measure Counts))) := by
  obtain ⟨C,hc,hu⟩ := hf.2 2 (by decide)
  simp only [sq_abs] at hu
  exact weak_moment ht hf.1 hc hu

end Mimics.Stability

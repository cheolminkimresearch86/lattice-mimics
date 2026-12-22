module

public import Mimics.ExteriorCharge

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {I D E S W V : Finset ℤ} {A : Finset (Finset ℤ)}
variable {U g χ F : ℤ → ℝ} {u : Finset ℤ → ℤ → ℝ}


def shell (t : ℝ) (i : ℤ) := t^2 / (t + |(i:ℝ)|)^2

theorem shell_nn (t : ℝ) (i : ℤ) : 0 ≤ shell t i := by unfold shell; positivity

theorem shell_partial {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∑ i ∈ box 0 n, shell t i ≤ 1 + 2*t - 2*t^2/(t+n) := by
  induction n with
  | zero => simp [box,shell];field_simp;linarith
  | succ n ih =>
    rw [shell_sum,Nat.cast_succ]
    have he : shell t (0-((n:ℤ)+1)) = t^2 / (t+(n+1))^2 := by
      rw [shell,zero_sub,Int.cast_neg,abs_neg]
      simp [abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
    have he' : shell t (0+((n:ℤ)+1)) = t^2 / (t+(n+1))^2 := by
      simp [shell,abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
    rw [he,he']
    have hu : t^2/(t+(n+1))^2 ≤ t^2/(t+n) - t^2/(t+(n+1)) := by
      field_simp
      linarith
    rw [mul_div_assoc] at ih ⊢
    linarith

theorem shell_bound {t : ℝ} (ht : 0 < t) :
    Summable (shell t) ∧ ∑' i, shell t i ≤ 1 + 2*t := by
  have h (s : Finset ℤ) : ∑ i ∈ s, shell t i ≤ 1 + 2*t := by
    obtain ⟨n,h⟩ := box_exists 0 s
    exact (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => shell_nn t i)).trans
      ((shell_partial ht n).trans (sub_le_self _ (by positivity)))
  exact ⟨summable_of_sum_le (fun _ => shell_nn _ _) h,
    Real.tsum_le_of_sum_le (fun _ => shell_nn _ _) h⟩

def envelope (x : ℝ) (i : ℤ) :=
  1 / x^40 / (1 + |(i:ℝ)| / x^7)^6

def exterior (x : ℝ) (i : ℤ) := envelope x i * (1 + |(i:ℝ)| + 2*x)^2

theorem env_nn {x : ℝ} (hx : 1 ≤ x) (i : ℤ) : 0 ≤ envelope x i := by
  have : 0 < x := by linarith
  unfold envelope;positivity

theorem ext_nn {x : ℝ} (hx : 1 ≤ x) (i : ℤ) : 0 ≤ exterior x i :=
  mul_nonneg (env_nn hx i) (sq_nonneg _)

theorem shell_comparison {x : ℝ} (hx : 1 ≤ x) (i : ℤ) :
    exterior x i ≤ (9/x^26) * shell (x^7) i := by
  have h : 0 < x := by linarith
  let y := 1 + |(i:ℝ)| / x^7
  have hy : 1 ≤ y := le_add_of_nonneg_right (by positivity)
  have hyp : 0 < y := by linarith
  have ht : x ≤ x^7 := le_self_pow₀ hx (by decide)
  have hw : x^7*y = x^7 + |(i:ℝ)| := by unfold y;field_simp
  have hu : 1 + |(i:ℝ)| + 2*x ≤ 3*(x^7*y^2) := by
    have h2 : x^7*y ≤ x^7*y^2 := mul_le_mul_of_nonneg_left
      (le_self_pow₀ hy (by decide)) (by positivity)
    linarith [abs_nonneg (i:ℝ)]
  unfold exterior envelope shell
  calc
    _ ≤ 1 / x^40 / y^6 * (3*(x^7*y^2))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
    _ = _ := by rw [←hw];field_simp;norm_num

theorem q_bound {x : ℝ} (hx : 1 ≤ x) :
    Summable (exterior x) ∧ ∑' i, exterior x i ≤ 27 / x^19 := by
  have h : 0 < x := by linarith
  obtain ⟨hs,hb⟩ := shell_bound (show 0 < x^7 by positivity)
  have ht := hs.mul_left (9/x^26)
  have he := Summable.of_nonneg_of_le (ext_nn hx) (shell_comparison hx) ht
  refine ⟨he,(he.tsum_le_tsum (shell_comparison hx) ht).trans ?_⟩
  rw [tsum_mul_left]
  have h1 : (∑' i, shell (x^7) i) ≤ 3*x^7 := by linarith [one_le_pow₀ hx (n:=7)]
  apply (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 9/x^26 by positivity)).trans
  field_simp
  norm_num

end Mimics.Pattern

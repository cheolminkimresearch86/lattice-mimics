module

public import Mimics.StableThin

@[expose] public section
noncomputable section
namespace Mimics.Stable
open Finset Mimics.Cover Mimics.Thin
open scoped ComplexConjugate Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]

open Complex Filter Topology

def form (w : Weight ι) (s : Family ι) (j : ι) (z : ι → ℂ) :=
   ∑ T ∈ s, (w T : ℂ) * ∏ i ∈ T.erase j, z i

def cross (A B : ℂ) := A.im * B.re - A.re * B.im

def Regular (w : Weight ι) (s : Family ι) : Prop :=
   ∀ (j : ι) (z : ι → ℂ), (∀ i, 0 ≤ (z i).im) →
   0 ≤ cross (form w (no s j) j z) (form w (yes s j) j z)

omit [Fintype ι] in
theorem split_var (w : Weight ι) (s : Family ι) (j : ι) (z : ι → ℂ) (u : ℂ) :
    gen w s (Function.update z j u) =
    form w (no s j) j z + form w (yes s j) j z * u := by
  unfold form no yes gen
  rw [sum_filter,sum_filter,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  have he : ∏ i ∈ T.erase j, Function.update z j u i = ∏ i ∈ T.erase j,z i :=
    prod_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
  by_cases hj : j ∈ T
  · rw [← prod_erase_mul T _ hj,he,Function.update_self]
    simp [hj,mul_assoc]
  · rw [erase_eq_of_notMem hj] at he
    simp [he,hj]

theorem scalar_test (A B : ℂ) (h : ∀ u : ℂ, 0 < u.im → A + B * u ≠ 0) :
    0 ≤ cross A B := by
  by_cases hb : B = 0
  · simp [cross,hb]
  have hn : (- (A / B)).im ≤ 0 :=
    le_of_not_gt (fun h0 => h _ h0 (by rw [mul_neg,mul_div_cancel₀ _ hb,add_neg_cancel]))
  rw [neg_im,div_im,← sub_div,neg_nonpos] at hn
  simpa [cross] using (le_div_iff₀ (normSq_pos.mpr hb)).mp hn

theorem cross_limit {A B : ℝ → ℂ} (ha : Continuous A) (hb : Continuous B)
    (h : ∀ ε : ℝ, 0 < ε → 0 ≤ cross (A ε) (B ε)) :
    0 ≤ cross (A 0) (B 0) := by
  have hc : Continuous (fun x => cross (A x) (B x)) := by
    unfold cross
    fun_prop
  exact ge_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_mem_nhdsWithin.mono fun _ he => h _ he)

omit [Fintype ι] in
theorem form_cont (w : Weight ι) (s : Family ι) (j : ι) (z : ι → ℂ) :
    Continuous fun ε : ℝ => form w s j (fun k => z k + ε * I) := by
  unfold form
  fun_prop

theorem upper_regular {w : Weight ι} (hw : Upper w) : Regular w univ := by
  intro j z hz
  have ht (ε : ℝ) (hε : 0 < ε) (u : ℂ) (hu : 0 < u.im) :
      gen w univ (Function.update (fun k => z k + ε*I) j u) ≠ 0 := by
    apply hw
    intro i
    by_cases hi : i = j
    · simpa [hi] using hu
    · rw [Function.update_of_ne hi]
      simpa using add_pos_of_nonneg_of_pos (hz i) hε
  have he := cross_limit (form_cont w (no univ j) j z) (form_cont w (yes univ j) j z)
    (fun ε hε => scalar_test _ _ (fun u hu => by rw [← split_var]; exact ht ε hε u hu))
  simpa using he

end Mimics.Stable

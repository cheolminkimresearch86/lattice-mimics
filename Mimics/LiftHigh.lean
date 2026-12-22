module

public import Mimics.LiftReference

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}

open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}

open Labels
open scoped Classical

theorem rolled_inj (hm : 0 < M) (j : Fin M) (u : Sites r)
    (hu : ∀ i k, |(u i:ℝ)-u k| < M) :
    Function.Injective (rolled hm j u) ↔ Function.Injective u := by
  refine ⟨fun he i k h => he (by simp [rolled,h]),fun h i k he => h ?_⟩
  have hh := (residue_eq hm _ _).mp he
  rw [add_sub_add_left_eq_sub] at hh
  exact residue_inj hm (hu i k) ((residue_eq hm _ _).mpr hh)

theorem original_coeff (hm : 0 < M) (hl : L ≤ M) (u : Sites r)
    (hu : ∀ i k, |(u i:ℝ)-u k| < M) :
    gridCoeff hm (original M L) u =
      if Function.Injective u then Thin.finiteHit hm L L (sitesOf u) else 0 := by
  have he (j : Fin M) :
      (∑ z, original M L z * choices z (rolled hm j u)) =
        if Function.Injective u then Thin.finiteHit hm L L (sitesOf u) else 0 := by
    rw [original_marginal hm hl, ← Thin.finite_shift hm hl le_rfl j.val]
    simp only [rolled_inj hm j u hu]
    have hs : sitesOf (rolled hm j u) =
        ((sitesOf u).image (· + (j.val:ℤ))).image (residue hm) := by
      simp only [sitesOf,image_image]
      exact image_congr fun i _ => by simp [rolled,Thin.rotation,add_comm]
    rw [hs];rfl
  have hM : (M:ℝ) ≠ 0 := by positivity
  rw [gridCoeff,Fintype.sum_prod_type,sum_comm]
  simp only [share,div_mul_eq_mul_div,←sum_div,he,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem original_limit {l m : ℕ → ℕ} {P : Measure Counts} (ha : 0 < a)
    (hp : Sampled a P) (hM : ∀ i, 0 < m i) (hL : ∀ i, l i ≤ m i)
    (hN : ∀ i, 0 < l i) (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun i => l i / (m i:ℝ)) atTop (𝓝 a)) (u : Sites r) :
    Tendsto (fun i => gridCoeff (hM i) (original (m i) (l i)) u) atTop
      (𝓝 (P.real (active u))) := by
  have hs : Tendsto (fun n => (m n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hb : ∀ᶠ n in atTop, ∀ i j, |(u i:ℝ) - u j| < (m n:ℝ) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      hs.eventually (eventually_gt_atTop _)
  by_cases hi : Function.Injective u
  · have h1 : Tendsto (fun i => l i / (l i:ℝ)) atTop (𝓝 1) := by
      simp only [fun i => div_self (show (l i:ℝ) ≠ 0 by exact_mod_cast (hN i).ne')]
      exact tendsto_const_nhds
    have h := Thin.hit_limit ha one_pos hM hL (fun _ => le_rfl) hm hr h1 (sitesOf u)
    have he : active u = {N : Counts | ∀ j ∈ sitesOf u, N j = 1} := by
      ext; simp [active,hi,sitesOf]
    rw [he,hp.2.2]
    rw [one_pow,one_mul] at h
    apply h.congr'
    filter_upwards [hb] with i h'
    rw [original_coeff (hM i) (hL i) u h',ite_eq_left hi]
  · rw [show active u = ∅ by ext; simp [active,hi],measureReal_empty]
    apply tendsto_const_nhds.congr'
    filter_upwards [hb] with i h'
    rw [original_coeff (hM i) (hL i) u h',ite_eq_right hi]

end Mimics.Quad

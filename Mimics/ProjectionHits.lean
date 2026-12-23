module

public import Mimics.MeanProjection

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s : ℕ}
set_option maxHeartbeats 1200000

theorem evaluation_probe (hm : 0 < M) (hl : L ≤ M) (i : Fin t) (ht : t < L)
    (j : Fin M) (u : ℝ) :
    (M:ℝ) * ∑ x : Fin t → Fin M with x i = j,
      extra (fourier M L) (fieldRow M L u) x =
      ((L:ℝ)/M) * gapPair L (u-point M L j) / (L-1) := by
  have hL : 1 < L := by have := i.isLt; omega
  rw [probe_density hm hl _ i ht,off_grid_pair hL]
  have hn : (L:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hL.ne')
  field_simp

/-- Variance of the physical angular frequencies, using the uncentred
first and second moments for modes zero through L-1. -/
def freqVar (L : ℕ) : ℝ :=
  (2*π/L)^2 * (((L:ℝ)-1)*(2*L-1)/6 - (((L:ℝ)-1)/2)^2)

theorem freqVar_exact (hL : 1 < L) :
    freqVar L = π^2/3*(1-(L:ℝ)⁻¹^2) := by
  have h : 0 < L := by omega
  unfold freqVar
  field_simp
  ring

theorem variance_probe (hm : 0 < M) (hl : L ≤ M) (i : Fin t) (ht : t < L) (j : Fin M) :
    (M:ℝ) * ∑ x : Fin t → Fin M with x i = j,
      extra (fourier M L) (jet L j) x =
      ((L:ℝ)/M) * freqVar L / (L-1) := by
  have hL : 1 < L := by have := i.isLt; omega
  rw [probe_density hm hl _ i ht,pair_jet hL,freqVar_exact hL]
  have hn : (L:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hL.ne')
  field_simp
  ring

theorem slope_probe (hm : 0 < M) (hl : t+s ≤ M) (i : Fin t) (hs : 0 < s)
    (j : Fin M) :
    (M:ℝ) * ∑ x : Fin t → Fin M with x i = j, jetEnergy s x j =
    let L := ((t+s:ℕ):ℝ)
    (L/M) * s * (π^2/3*(1-L⁻¹^2)) / (L-1) := by
  have hL : 1 < t+s := by have := i.isLt; omega
  have he (x : Fin t → Fin M) (hx : x ∈ univ.filter fun z => z i = j) :
      jetEnergy s x j = s * extra (fourier M (t+s)) (jet (t+s) j) x :=
    jet_weight hm hl hs x (mem_image.mpr ⟨i,mem_univ i,(mem_filter.mp hx).2⟩)
  rw [sum_congr rfl he,←mul_sum,mul_left_comm,variance_probe hm hl _ (by omega),freqVar_exact hL]
  dsimp only
  ring

theorem variance_total (hm : 0 < M) (hl : L ≤ M) (hL : 1 < L) (ht : t < L) :
    ∑ x : Fin t → Fin M, ∑ j ∈ sitesOf x, extra (fourier M L) (jet L j) x =
      t * (π^2 * (L+1:ℝ) / (3*M*L)) := by
  let V := fourier M L
  have hh (x : Fin t → Fin M) : ∑ j ∈ sitesOf x, extra V (jet L j) x =
      ∑ i, extra V (jet L (x i)) x := by
    by_cases hx : Function.Injective x
    · exact sum_image hx.injOn
    · simp [extra_repeat V _ x hx]
  have he (i : Fin t) : ∑ x : Fin t → Fin M, extra V (jet L (x i)) x =
      π^2 * (L+1:ℝ) / (3*M*L) := by
    rw [←sum_fiberwise_of_maps_to (t:=univ) (g:=fun x => x i) (fun _ _ => mem_univ _)]
    have hu (j : Fin M) : ∑ x : Fin t → Fin M with x i = j, extra V (jet L (x i)) x =
        ((L:ℝ)/M)*freqVar L/(L-1)/M := by
      rw [eq_div_iff (show (M:ℝ) ≠ 0 by positivity),mul_comm,←variance_probe hm hl i ht j]
      apply congrArg (fun r : ℝ => (M:ℝ) * r)
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]
    simp_rw [hu]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,freqVar_exact hL]
    have hn : (L:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hL.ne')
    field_simp
    ring
  change ∑ x : Fin t → Fin M, ∑ j ∈ sitesOf x, extra V (jet L j) x = _
  simp_rw [hh]
  rw [sum_comm]
  simp_rw [he]
  simp

end Mimics.Quad

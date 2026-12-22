module

public import Mimics.FreeWave

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}

open scoped ComplexOrder
variable {n r : ℕ}

variable {V : Matrix (Fin M) (Fin L) ℂ}

theorem extra_zero (x : Fin t → Fin M) (V : Matrix (Fin M) (Fin L) ℂ) :
    extra V 0 x = 0 := by
  have h := free_bound (V ∘ x) 0
  simp only [Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    sum_const_zero,mul_zero] at h
  rw [extra,massG,le_antisymm h (vol_nn _),zero_div]

theorem extra_fiber (hv : Vᴴ * V = 1) (v : Fin L → ℂ) (i : Fin t) (ht : t < L)
    (j : Fin M) :
    ∑ x : Fin t → Fin M with x i = j, extra V v x =
      extra V v (fun _ : Fin 1 => j) := by
  have he (x : Fin t → Fin M) (b : Fin M) :
      extra V (if b = j then v else 0) x = if b = j then extra V v x else 0 := by
    split <;> simp [extra_zero]
  have hh (k : Fin M) :
      extra V (if k = j then v else 0) (fun _ : Fin 1 => k) =
        if k = j then extra V v (fun _ : Fin 1 => k) else 0 := by
    split <;> simp [extra_zero]
  have h := extra_label hv (fun k => if k = j then v else 0) i ht
  simp only [hh, he] at h
  rw [sum_filter]
  simpa using h

theorem off_grid (hm : 0 < M) (hl : L ≤ M) (i : Fin t) (ht : t < L)
    (j : Fin M) (u : ℝ) :
    (M:ℝ) * ∑ x : Fin t → Fin M with x i = j,
      extra (fourier M L) (fieldRow M L u) x =
      ((L:ℝ)/M) * gapPair L (u-point M L j) / (L-1) := by
  have hL : 1 < L := by have := i.isLt; omega
  rw [extra_fiber (fourier_orthogonal hl hm) _ _ ht,off_grid_pair hL]
  have hn : (L:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hL.ne')
  field_simp

theorem off_grid_slope (hm : 0 < M) (hl : t+s ≤ M) (i : Fin t) (hs : 0 < s)
    (j : Fin M) :
    (M:ℝ) * ∑ x : Fin t → Fin M with x i = j,
      slope (t+s) (sitesOf x) j * influence s x j =
      let L := ((t+s:ℕ):ℝ)
      (L/M) * s * (π^2/3 * (1-L⁻¹^2)) / (L-1) := by
  have hL : 1 < t+s := by have := i.isLt; omega
  have he (x : Fin t → Fin M) (hx : x ∈ univ.filter fun z => z i = j) :
      slope (t+s) (sitesOf x) j * influence s x j =
      s * extra (fourier M (t+s)) (jet (t+s) j) x :=
    jet_weight hm hl hs x (mem_image.mpr ⟨i,mem_univ i,(mem_filter.mp hx).2⟩)
  rw [sum_congr rfl he,←mul_sum,extra_fiber (fourier_orthogonal hl hm) _ _ (by omega),
    pair_jet hL]
  have hn : ((t+s:ℕ):ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hL.ne')
  dsimp only
  field_simp
  ring

end Mimics.Quad

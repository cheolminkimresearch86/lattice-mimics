module

public import Mimics.OffGrid

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}

open scoped ComplexOrder
variable {n r : ℕ}

theorem avg_order (f : Finset (Fin M) → ℝ) :
    avg M L t f = ∑ x : Fin t → Fin M, ordered (prob M L) x * f (sitesOf x) := by
  have hi (x : Fin t → Fin M) (_ : x ∈ univ) : sitesOf x ∈ univ := mem_univ _
  rw [avg,← sum_fiberwise_of_maps_to hi]
  refine sum_congr rfl fun T _ => ?_
  rw [Thin.dist,←targets,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

def jetEnergy (s : ℕ) (x : Fin t → Fin M) (j : Fin M) :=
  slope (t+s) (sitesOf x) j * influence s x j

theorem energy_sum (hm : 0 < M) (hl : t+s ≤ M) (hL : 1 < t+s) (hs : 0 < s) :
    ∑ x : Fin t → Fin M, ∑ j ∈ sitesOf x, jetEnergy s x j =
      s * (t * (π^2 * (((t+s:ℕ):ℝ)+1) / (3*M*(t+s:ℕ)))) := by
  have he (x : Fin t → Fin M) :
      ∑ j ∈ sitesOf x, jetEnergy s x j =
        s * ∑ j ∈ sitesOf x, extra (fourier M (t+s)) (jet (t+s) j) x := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => jet_weight hm hl hs x hj
  simp_rw [he,←mul_sum]
  rw [jet_total hm hl hL (by omega : t < t+s)]

theorem energy_single (hm : 0 < M) (hl : t+s ≤ M) (hs : 0 < s)
    (x : Fin t → Fin M) {j : Fin M} (hj : j ∈ sitesOf x) :
    jetEnergy s x j ≤ ordered (prob M (t+s)) x * (4*π^2*(((t+s:ℕ):ℝ)/M)) := by
  rw [jetEnergy,jet_weight hm hl hs x hj,show (s:ℝ) = ((t+s:ℕ):ℝ)-t by push_cast; ring]
  exact (extra_bound (fourier_orthogonal hl hm) _ _ (by omega)).trans
    (mul_le_mul_of_nonneg_left (jet_norm (by omega) j) (ordered_nonneg (grid_fixed hm hl) x))

theorem loss_bound (hm : 0 < M) (hl : t+s ≤ M) (hs : 0 < s)
    (Y : Finset (Fin M) → Finset (Fin M)) :
    ∑ x : Fin t → Fin M, ∑ j ∈ sitesOf x \ Y (sitesOf x), jetEnergy s x j ≤
      avg M (t+s) t (fun T => ((T \ Y T).card:ℝ)) * (4*π^2*(((t+s:ℕ):ℝ)/M)) := by
  rw [avg_order,sum_mul]
  refine sum_le_sum fun x _ => ?_
  have he := sum_le_sum (s := sitesOf x \ Y (sitesOf x)) fun j hj =>
    energy_single hm hl hs x (mem_sdiff.mp hj).1
  rw [sum_const,nsmul_eq_mul] at he
  exact he.trans_eq (by ring)

theorem energy_bill (hm : 0 < M) (hl : t+s ≤ M) (hL : 1 < t+s) (hs : 0 < s)
    {β A δ : ℝ} (hc : avg M (t+s) t (fun T =>
      ((T \ centers (t+s) t β A T).card:ℝ)) ≤ δ*M) :
    let L := ((t+s:ℕ):ℝ)
    (t/L * (1-t/L) * ((L+1)/M) / 3 - 4*δ)*π^2*L ≤ energyAt M t s β A := by
  let Y := centers (M:=M) (t+s) t β A
  have hy (T : Finset (Fin M)) : Y T ⊆ T := fun j hj => ((center_iff ..).mp hj).1
  have he : ∑ x : Fin t → Fin M, ∑ j ∈ sitesOf x, jetEnergy s x j =
      (∑ x : Fin t → Fin M, ∑ j ∈ sitesOf x \ Y (sitesOf x), jetEnergy s x j) +
      energyAt M t s β A := by
    unfold energyAt energy
    rw [←sum_add_distrib]
    exact sum_congr rfl fun x _ => (sum_sdiff (hy (sitesOf x))).symm
  have hb := (loss_bound hm hl hs Y).trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [energy_sum hm hl hL hs] at he
  dsimp only
  calc
    _ = s * (t * (π^2 * (((t+s:ℕ):ℝ)+1) / (3*M*(t+s:ℕ)))) -
        δ*M*(4*π^2*(((t+s:ℕ):ℝ)/M)) := by
      have hh : (0:ℝ) < (t+s:ℕ) := by exact_mod_cast (show 0 < t+s by omega)
      field_simp
      push_cast
      ring
    _ ≤ _ := by rw [he];exact sub_le_iff_le_add'.mpr (add_le_add_left hb _)

end Mimics.Quad

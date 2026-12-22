module

public import Mimics.SwitchLaw

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

open Matrix FiniteLaw
open scoped Matrix ComplexConjugate

open Mimics.Cycle
variable [Fintype ι] {p q : Weight ι} {r : ℕ} {K : Matrix ι ι ℂ} {v : ι → ℂ}

theorem level_mono (hk : K.IsHermitian) (hp : LevelLaw p r K)
    (hq : LevelLaw q (r+1) (expand K v)) {f : Weight ι} (hf : Monotone f) :
    val p (layer ι r) f ≤ val q (layer ι (r+1)) f := by
  have hw := mixture_pos p q hp.nonneg hq.nonneg
  have hh := determinant_pairs hw
  have hd := switch_dpp hk hp hq
  let g : Weight (Option ι) := fun x => f x.eraseNone
  have hg : Rising (mixture p q) (layer (Option ι) (r+1)) g none := by
    intro x _ y _ _ _ h
    apply hf
    intro j hj
    exact mem_eraseNone.mpr (h (mem_erase.mpr ⟨by simp,mem_eraseNone.mp hj⟩))
  have h := feder_mihail (r := r+1) hw hh hd (fun _ ht => (mem_filter.mp ht).2) hg
  unfold g at h
  rw [D_cross,yes_value,no_value,no_weight,yes_weight,hp.norm,hq.norm,
    mul_one,mul_one,sub_nonpos] at h
  exact h

theorem nested_mono {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    {V : Matrix ι κ ℂ} {U : Matrix ι κ' ℂ} (hv : Vᴴ * V = 1) (hu : Uᴴ * U = 1)
    (he : U * Uᴴ = expand (V * Vᴴ) v) (hr : Fintype.card κ' = Fintype.card κ + 1)
    {f : Weight ι} (hf : Monotone f) :
    (∑ t, weight V t * f t) ≤ ∑ t, weight U t * f t := by
  have ht := level_isometry hu
  rw [he,hr] at ht
  have h := level_mono (isHermitian_mul_conjTranspose_self _) (level_isometry hv) ht hf
  rw [← avg_all V hv,← avg_all U hu,avg,avg,layer_mass V hv,layer_mass U hu,div_one,div_one,hr]
  exact h

theorem adjacent_gram (M L : ℕ) :
    fourier M (L+1) * (fourier M (L+1))ᴴ =
      expand (fourier M L * (fourier M L)ᴴ) (fun i => entry M i.val L) := by
  ext i j
  simp only [Matrix.mul_apply,expand,Matrix.of_apply,conjTranspose_apply,Complex.star_def,
    Fin.sum_univ_castSucc,fourier,Fin.val_castSucc,Fin.val_last]

theorem mode_mono {M L L' : ℕ} (hm : 0 < M) (hl : L ≤ L') (hu : L' ≤ M)
    {f : Weight (Fin M)} (hf : Monotone f) :
    (∑ t, prob M L t * f t) ≤ ∑ t, prob M L' t * f t := by
  induction L', hl using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    exact (ih (by omega)).trans (nested_mono (fourier_orthogonal (by omega : n ≤ M) hm)
      (fourier_orthogonal hu hm) (adjacent_gram M n) (by simp) hf)

end Mimics.Cover

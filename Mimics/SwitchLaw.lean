module

public import Mimics.SwitchKernel

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

open Matrix FiniteLaw
open scoped Matrix ComplexConjugate

open Function
variable [Fintype ι]

structure LevelLaw (p : Weight ι) (r : ℕ) (K : Matrix ι ι ℂ) : Prop where
  nonneg : ∀ t, 0 ≤ p t
  norm : mass p (layer ι r) = 1
  det : ∀ I, (mass p (incl (layer ι r) I) : ℂ) = minor K I

variable {p q : Weight ι} {r : ℕ} {K : Matrix ι ι ℂ} {v : ι → ℂ}

theorem level_isometry {κ : Type} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ ℂ}
    (hv : Vᴴ * V = 1) : LevelLaw (weight V) (Fintype.card κ) (V*Vᴴ) where
  nonneg := weight_nonneg V
  norm := layer_mass V hv
  det I := by
    rw [← weight_inclusion V hv]
    congr 1
    refine sum_subset (filter_subset_filter _ (subset_univ _)) ?_
    intro t ht hn
    exact off_layer V t (fun ht' => hn (mem_filter.mpr ⟨ht',(mem_filter.mp ht).2⟩))

theorem switch_norm (hp : LevelLaw p r K) (hq : LevelLaw q (r+1) (expand K v)) :
    mass (mixture p q) (layer (Option ι) (r+1)) = 2 := by
  rw [split_mass _ _ none,yes_weight,no_weight,hp.norm,hq.norm]
  norm_num

theorem switch_has_pivot (hp : LevelLaw p r K) (hq : LevelLaw q (r+1) (expand K v)) :
    Varies (mixture p q) (layer (Option ι) (r+1)) none := by
  unfold Varies
  rw [yes_weight,no_weight,hp.norm,hq.norm]
  norm_num

theorem switch_on (hp : LevelLaw p r K) (q : Weight ι) (I : Finset ι) :
    (mass (mixture p q) (incl (layer (Option ι) (r+1)) (insertNone I)) : ℂ) =
      2 * minor (auxiliary K v) (insertNone I) := by
  have h : insertNone I = insert none (I.map Embedding.some) := by
    ext (x|x) <;> simp
  rw [minor_on, h, ← incl_yes, incl_yes_switch, hp.det]
  ring

theorem switch_both (hp : LevelLaw p r K) (hq : LevelLaw q (r+1) (expand K v)) (I : Finset ι) :
    (mass (mixture p q) (incl (layer (Option ι) (r+1)) (I.map Embedding.some)) : ℂ) =
      2 * minor (auxiliary K v) (I.map Embedding.some) := by
  rw [minor_off,split_incl _ _ none,incl_yes_switch,incl_no_switch,Complex.ofReal_add,
    hp.det,hq.det]

theorem switch_dpp (hk : K.IsHermitian) (hp : LevelLaw p r K)
    (hq : LevelLaw q (r+1) (expand K v)) :
    Admissible (mixture p q) (layer (Option ι) (r+1)) := by
  refine ⟨auxiliary K v,auxiliary_herm _ _ hk,?_⟩
  intro I _
  rw [switch_norm hp hq,Complex.ofReal_ofNat]
  by_cases hi : none ∈ I
  · simpa [insert_eq_of_mem hi] using switch_on (v := v) hp q I.eraseNone
  · simpa [erase_eq_of_notMem hi] using switch_both hp hq I.eraseNone

end Mimics.Cover

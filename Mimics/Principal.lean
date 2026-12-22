module

public import Mimics.GenRows

@[expose] public section
noncomputable section
namespace Mimics.Labels
open Finset Mimics.Cover Mimics.Thin Mimics.FiniteLaw
open scoped Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι] {r L : ℕ} {w : Weight ι}

open Matrix Mimics.Stable

variable {κ : Type} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ ℂ}

theorem generating (hv : Vᴴ * V = 1) (z : ι → ℂ) :
    gen (weight V) univ (fun i => 1 + z i) = (1 + Vᴴ * diagonal z * V).det := by
  have hd : diagonal (fun i => 1 + z i) = 1 + diagonal z := by
    ext i j
    by_cases hi : i = j <;> simp [hi]
  rw [gen_det _ hv,hd,Matrix.add_mul,Matrix.one_mul,← add_assoc,sub_add_cancel,
    ← Matrix.mul_assoc,det_one_add_mul_comm,← Matrix.mul_assoc]

theorem principal (hv : Vᴴ * V = 1) (z : ι → ℂ) :
    (1 + Vᴴ * diagonal z * V).det =
       ∑ I, minor (V * Vᴴ) I * ∏ i ∈ I, z i := by
  rw [← generating hv,gen]
  have he (S : Finset ι) : ∏ i ∈ S, (1 + z i) =
      ∑ I, if I ⊆ S then ∏ i ∈ I,z i else 0 := by
    simp_rw [add_comm (1:ℂ)]
    rw [prod_add z (fun _ => 1),← sum_filter,
      show univ.filter (· ⊆ S) = S.powerset by ext; simp]
    simp
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [← weight_inclusion V hv I,Complex.ofReal_sum,sum_filter,sum_mul]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : I ⊆ S <;> simp [h]

theorem square_expansion (hv : Vᴴ * V = 1) (z : ι → ℂ) :
    (∑ S with S.card = Fintype.card κ, (weight V S : ℂ) * ∏ i ∈ S, (1+z i)) =
       ∑ I, minor (V * Vᴴ) I * ∏ i ∈ I,z i := by
  rw [← principal hv,← generating hv]
  refine sum_subset (filter_subset _ _) ?_
  intro S _ h
  have he : S.card ≠ Fintype.card κ := by simpa using h
  simp [weight,he]

end Mimics.Labels

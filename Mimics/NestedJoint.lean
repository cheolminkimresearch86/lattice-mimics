module

public import Mimics.Transport
public import Mimics.RankOne
public import Mimics.Domination

@[expose] public section
noncomputable section
namespace Mimics.Transport
open Finset
open Matrix Mimics.Cover Mimics.FiniteLaw Mimics.Cycle
open scoped Matrix ComplexConjugate
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']
  [DecidableEq ι] [DecidableEq κ] [DecidableEq κ']
  {V : Matrix ι κ ℂ} {U : Matrix ι κ' ℂ}

omit [DecidableEq ι] in
theorem projection_idem (hv : Vᴴ * V = 1) :
    (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul]

omit [DecidableEq ι] in
theorem expand_of_nested (hv : Vᴴ * V = 1) (hu : Uᴴ * U = 1)
    (hs : U * Uᴴ * V = V) (hr : Fintype.card κ' = Fintype.card κ + 1) :
    ∃ v, U * Uᴴ = expand (V * Vᴴ) v := by
  let K := U * Uᴴ - V * Vᴴ
  have hh : K.IsHermitian := (isHermitian_mul_conjTranspose_self U).sub
    (isHermitian_mul_conjTranspose_self V)
  have h1 : U * Uᴴ * (V * Vᴴ) = V * Vᴴ := by rw [← Matrix.mul_assoc,hs]
  have h2 : V * Vᴴ * (U * Uᴴ) = V * Vᴴ := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg conjTranspose h1
  have hi : K * K = K := by
    unfold K
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,projection_idem hu,
      projection_idem hv,h1,h2,sub_self,sub_zero]
  have ht : K.trace = 1 := by
    unfold K
    rw [trace_sub,trace_mul_comm U,trace_mul_comm V,hv,hu,
      trace_one,trace_one,hr,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
  obtain ⟨v,hv'⟩ := rank_one hh hi ht
  refine ⟨v,?_⟩
  ext i j
  exact (sub_eq_iff_eq_add'.mp (hv' i j))

theorem nested_coupling (hv : Vᴴ * V = 1) (hu : Uᴴ * U = 1)
    (hs : U * Uᴴ * V = V) (hr : Fintype.card κ' = Fintype.card κ + 1) :
    ∃ π, Joint (weight V) (weight U) π := by
  obtain ⟨v,he⟩ := expand_of_nested hv hu hs hr
  exact coupling (weight_nonneg V) (weight_nonneg U)
    (fun _ h => nested_mono hv hu he hr h)

theorem mode_coupling {M L L' : ℕ} (hm : 0 < M) (hl : L ≤ L') (hu : L' ≤ M) :
    ∃ π, Joint (prob M L) (prob M L') π :=
  coupling (weight_nonneg _) (weight_nonneg _) (fun _ hf => mode_mono hm hl hu hf)

end Mimics.Transport

module

public import Mimics.PairDPP
public import Mimics.Tails
public import Mimics.CycleFourier

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

open Matrix FiniteLaw
open scoped Matrix ComplexConjugate

variable [Fintype ι] {κ : Type} [Fintype κ] [DecidableEq κ] (V : Matrix ι κ ℂ)

def layer (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) : Family ι :=
  univ.filter (fun t : Finset ι => t.card = r)

omit [DecidableEq κ] in
theorem off_layer (t : Finset ι) (h : t ∉ layer ι (Fintype.card κ)) : weight V t = 0 := by
  simp only [layer,mem_filter,mem_univ,true_and] at h
  simp [weight,h]

theorem layer_mass (hv : Vᴴ * V = 1) : mass (weight V) (layer ι (Fintype.card κ)) = 1 := by
  rw [← weight_sum V hv]
  exact sum_subset (subset_univ _) (fun t _ h => off_layer V t h)

theorem projection_rep (hv : Vᴴ * V = 1) :
    Admissible (weight V) (layer ι (Fintype.card κ)) := by
  refine ⟨V * Vᴴ, isHermitian_mul_conjTranspose_self _,?_⟩
  intro I _
  rw [layer_mass V hv,Complex.ofReal_one,one_mul,← weight_inclusion V hv]
  congr 1
  refine sum_subset (filter_subset_filter _ (subset_univ _)) ?_
  intro t ht hn
  exact off_layer V t (fun ht' => hn (mem_filter.mpr ⟨ht',(mem_filter.mp ht).2⟩))

theorem avg_all (hv : Vᴴ * V = 1) (f : Weight ι) :
    avg (weight V) (layer ι (Fintype.card κ)) f = ∑ t, weight V t * f t := by
  classical
  rw [avg,layer_mass V hv,div_one]
  exact sum_subset (subset_univ _) (fun t _ h => by rw [off_layer V t h,zero_mul])

theorem projection_mgf (hv : Vᴴ * V = 1) {f : Weight ι} {c : ι → ℝ}
    (hf : Osc c f) (u : ℝ) :
    (∑ t, weight V t * Real.exp (u*f t)) ≤
      Real.exp (u*(∑ t, weight V t * f t) + u^2*(∑ j,c j^2)/2) := by
  have hw := weight_nonneg V
  have ht := fixed_mgf (r := Fintype.card κ) hw (determinant_pairs hw)
    (projection_rep V hv) (fun _ h => (mem_filter.mp h).2) (by rw [layer_mass V hv];norm_num) hf u
  rw [avg_all V hv, layer_mass V hv, one_mul] at ht
  rw [← avg_all V hv (fun t => Real.exp (u*f t)), avg, layer_mass V hv,div_one]
  exact ht

theorem projection_tail (hv : Vᴴ * V = 1) {f : Weight ι} {c : ι → ℝ}
    (hf : Osc c f) (h : 0 < ∑ j,c j^2) {u : ℝ} (hu : 0 < u) :
    (∑ t with u < |f t - ∑ x, weight V x * f x|,weight V t) ≤
      2 * Real.exp (-(u^2)/(2 * ∑ j,c j^2)) := by
  have ht := chernoff (s := univ) (f := f) (m := ∑ x, weight V x * f x)
    (weight_nonneg V) (fun t => by rw [mass,weight_sum V hv,one_mul]; exact projection_mgf V hv hf t) h hu
  rw [show mass (weight V) univ = 1 from weight_sum V hv, one_mul] at ht
  exact ht

theorem cycle_tail {M L : ℕ} (hm : 0 < M) (hl : L ≤ M)
    {f : Weight (Fin M)} {c : Fin M → ℝ} (hf : Osc c f) (h : 0 < ∑ j,c j^2)
    {u : ℝ} (hu : 0 < u) :
    (∑ t with u < |f t - ∑ x, Cycle.prob M L x * f x|,Cycle.prob M L t) ≤
      2 * Real.exp (-(u^2)/(2 * ∑ j,c j^2)) :=
  projection_tail _ (Cycle.fourier_orthogonal hl hm) hf h hu

end Mimics.Cover

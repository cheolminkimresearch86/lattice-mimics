module

public import Mimics.HoleMinors
public import Mimics.Density
public import Mimics.Envelope

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
variable {ι : Type} [Fintype ι] {r : ℕ}

def pack (g : ℝ → ℝ) (x : Coordinates r) : ℂ := ∏ i, (g (x i) : ℂ)

def block (v : ι → ℝ → ℂ) (x : Coordinates r) : Matrix (Fin r) (Fin r) ℂ :=
  .of fun i j => ∑ k, v k (x i) * conj (v k (x j))

def term (g : ℝ → ℝ) (v : ι → ℝ → ℂ) (i j : ι) (x : ℝ) : ℂ :=
  g x * (v i x * conj (v j x))

def compress (g : ℝ → ℝ) (v : ι → ℝ → ℂ) : Matrix ι ι ℂ :=
  .of fun i j => ∫ x, term g v i j x

variable (g : ℝ → ℝ) (v : ι → ℝ → ℂ)

def integrand (σ : Equiv.Perm (Fin r)) (p : Fin r → ι) (x : Coordinates r) :=
  ∏ i, term g v (p (σ i)) (p i) (x i)


theorem expand_block (x : Coordinates r) :
    pack g x * (block v x).det =
      ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ p : Fin r → ι, integrand g v σ p x := by
  rw [Matrix.det_apply',← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin r))),mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Equiv.inv_apply,Equiv.Perm.sign_inv,block,of_apply]
  rw [mul_left_comm, Fintype.prod_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  simp only [pack,integrand,term,prod_mul_distrib]
  rw [← Equiv.prod_comp σ (fun i => v (p i) (x (σ⁻¹ i)))]
  simp

theorem determinant_integral (hi : ∀ i j, Integrable (term g v i j)) (r : ℕ) :
    (∫ x : Coordinates r, pack g x * (block v x).det) =
      ∑ p : Fin r → ι, ((compress g v).submatrix p p).det := by
  have hi' (σ : Equiv.Perm (Fin r)) (p : Fin r → ι) : Integrable (integrand g v σ p) :=
    Integrable.fintype_prod (f := fun i => term g v (p (σ i)) (p i))
      (μ := fun _ => volume) (fun _ => hi _ _)
  simp_rw [expand_block,Matrix.det_apply']
  rw [integral_finsetSum _ (fun σ _ =>
    (integrable_finsetSum _ (fun p _ => hi' σ p)).const_mul _),sum_comm (s := (univ : Finset (Fin r → ι)))]
  refine sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul,integral_finsetSum _ (fun p _ => hi' σ p),mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [show (∫ x, integrand g v σ p x) = ∏ i, ∫ y, term g v (p (σ i)) (p i) y from
    integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) (fun i => term g v (p (σ i)) (p i))]
  rfl

end Mimics.Hole

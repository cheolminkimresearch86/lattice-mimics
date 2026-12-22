module

public import Work2.PairProduct
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section

noncomputable section
open MeasureTheory Set SchwartzMap
open scoped FourierTransform
namespace Work2.W8
open Model

def firstCoordinate : Coordinates 1 ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => x 0
      invFun := fun t _ => t
      left_inv := fun x => funext (fun i => congrArg x (Subsingleton.elim 0 i))
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def splitCoordinate (n : ℕ) : Coordinates (n+1) ≃L[ℝ] ℝ × Coordinates n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0,fun i => x i.succ)
      invFun := fun z => Fin.cons z.1 z.2
      left_inv := fun x => funext (Fin.cases rfl (fun _ => rfl))
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

-- L2 port. Use the same primitive recursion without a compiler helper.
def cellTensor (F : SchwartzMap ℝ ℂ) : (n : ℕ) → SchwartzMap (Coordinates (n+1)) ℂ :=
  Nat.rec (motive := fun n => SchwartzMap (Coordinates (n+1)) ℂ)
    (compCLMOfContinuousLinearEquiv ℂ firstCoordinate F)
    (fun n prev => compCLMOfContinuousLinearEquiv ℂ (splitCoordinate (n+1)) (externalProduct F prev))

theorem cellTensor_apply (F : SchwartzMap ℝ ℂ) (n : ℕ) (x : Coordinates (n+1)) :
    cellTensor F n x = ∏ i, F (x i) := by
  induction n with
  | zero => simp [cellTensor]; rfl
  | succ n ih =>
    change F (x 0) * cellTensor F n (fun i => x i.succ) = _
    rw [ih]
    exact (Fin.prod_univ_succ (fun i : Fin (n+2) => F (x i))).symm

theorem fourier_cellTensor (F : SchwartzMap ℝ ℂ) (n : ℕ) (ξ : Coordinates (n+1)) :
    fourier (cellTensor F n) ξ = ∏ i, (𝓕 (F : ℝ → ℂ)) (ξ i) := by
  let w (i : Fin (n+1)) (t : ℝ) := Complex.exp (((-2*Real.pi*t*ξ i:ℝ):ℂ)*Complex.I)
  have H (x : Coordinates (n+1)) :
      Complex.exp (((-2*Real.pi* ∑ i, x i*ξ i:ℝ):ℂ)*Complex.I) = ∏ i, w i (x i) := by
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Model.fourier]
  simp_rw [cellTensor_apply,H,← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (ι := Fin (n+1)) (E := fun _ => ℝ) (fun i t => F t * w i t)]
  apply Finset.prod_congr rfl
  intro i _
  change _ = 𝓕 (F : ℝ → ℂ) (ξ i)
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change F x * Complex.exp _ = Complex.exp _ * F x
  rw [mul_comm]

theorem strict_cellTensor (F : SchwartzMap ℝ ℂ) {d : ℝ}
    (hd : tsupport (𝓕 (F : ℝ → ℂ)) ⊆ Icc (-d) d) (n : ℕ) (hn : (n+1:ℕ)*d < 2) :
    StrictTest (cellTensor F n) := by
  classical
  let S : Set (Coordinates (n+1)) := univ.pi (fun _ => Icc (-d) d)
  have hS : IsCompact S := isCompact_univ_pi (fun _ => isCompact_Icc)
  have H : tsupport (fourier (cellTensor F n)) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro ξ hξ i _
    by_contra hh
    have hi := image_eq_zero_of_notMem_tsupport (fun ht => hh (hd ht))
    exact hξ (by rw [fourier_cellTensor]; apply Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine ⟨hS.of_isClosed_subset (isClosed_tsupport _) H, ?_⟩
  intro ξ hξ
  apply lt_of_le_of_lt _ hn
  calc
    ∑ i, |ξ i| ≤ ∑ _ : Fin (n+1), d := Finset.sum_le_sum (fun i _ => abs_le.mpr (H hξ i (mem_univ _)))
    _ = _ := by simp

#print axioms strict_cellTensor
end Work2.W8

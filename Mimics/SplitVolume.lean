module

public import Mimics.SharedBound

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {r : ℕ}
def splitVol (r : ℕ) : Coordinates (r+r) ≃ᵐ Coordinates r × Coordinates r :=
  (MeasurableEquiv.arrowCongr' finSumFinEquiv.symm (MeasurableEquiv.refl ℝ)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

theorem split_preserving (r : ℕ) : MeasurePreserving (splitVol r) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ Fin r => ℝ)).comp
    (volume_preserving_arrowCongr' finSumFinEquiv.symm (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume))

def splitLin (r : ℕ) : Coordinates (r+r) ≃L[ℝ] Coordinates r × Coordinates r :=
  LinearEquiv.toContinuousLinearEquiv
    { toEquiv := (splitVol r).toEquiv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem split_eval (z : Coordinates (r+r)) :
    splitLin r z = (front z,back z) := rfl

theorem integral_split {L : Type*} [RCLike L] (f g : Coordinates r → L) :
    (∫ z : Coordinates (r+r), f (front z) * g (back z)) =
    (∫ x, f x) * ∫ y, g y :=
  ((split_preserving r).integral_comp (splitVol r).measurableEmbedding
    (fun p => f p.1 * g p.2)).trans (integral_prod_mul f g)

theorem integrable_split {L : Type*} [RCLike L] {f g : Coordinates r → L}
    (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun z : Coordinates (r+r) => f (front z) * g (back z)) :=
  (split_preserving r).integrable_comp_of_integrable (hf.mul_prod hg)

def jointTest (F : SchwartzMap (Coordinates r) ℂ) (t u : ℝ) :
    SchwartzMap (Coordinates (r+r)) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitLin r)
    (externalProduct (translated F (fun _ => t))
      (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap (translated F (fun _ => u))))

theorem joint_eval (F : SchwartzMap (Coordinates r) ℂ) (t u : ℝ) :
    ⇑(jointTest F t u) = joint F t u := rfl

end Mimics.Alignment

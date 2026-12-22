module

public import Mimics.Periodization

@[expose] public section
/-! Descent of a lattice sum to the unit torus. -/
noncomputable section
open Topology Filter Work2.Model
namespace Mimics.Sampling

variable {r : ℕ}

def tor (x : Coordinates r) : UnitAddTorus (Fin r) := fun i => (x i : UnitAddCircle)

theorem tor_quot (r : ℕ) : IsQuotientMap (@tor r) := by
  have h : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.piMap (ι := Fin r)
    (f := fun _ => (fun x : ℝ => (x : UnitAddCircle))) (fun _ => h)).isQuotientMap

theorem tor_z (x : Coordinates r) (j : Sites r) : tor (x + vec j) = tor x := by
  funext i
  simp [tor, vec]

theorem tor_fiber {x y : Coordinates r} (h : tor x = tor y) : ∃ j : Sites r, x = y + vec j := by
  have hx (i : Fin r) : ∃ n : ℤ, n • (1:ℝ) = x i - y i := by
    apply (AddCircle.coe_eq_zero_iff 1).mp
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact congrFun h i
  choose j hj using hx
  refine ⟨j, ?_⟩
  funext i
  have he := hj i
  simp only [zsmul_eq_mul, mul_one] at he
  change x i = y i + (j i : ℝ)
  linarith

theorem factors (f : Coordinates r → ℂ) : Function.FactorsThrough (periodize f) tor := by
  intro x y h
  obtain ⟨j,rfl⟩ := tor_fiber h
  have he := (Equiv.addLeft j).tsum_eq (fun k => f (y + vec k))
  simpa only [periodize, Equiv.coe_addLeft, vec_add, add_assoc] using he

theorem descends {f : Coordinates r → ℂ} (hf : Continuous f)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C * radial x) :
    ∃ H : ContinuousMap (UnitAddTorus (Fin r)) ℂ, ∀ x, H (tor x) = periodize f x := by
  let q : ContinuousMap (Coordinates r) (UnitAddTorus (Fin r)) := ⟨tor, (tor_quot r).continuous⟩
  let g : ContinuousMap (Coordinates r) ℂ := ⟨periodize f, continuous_periodize hf hc hb⟩
  have h : IsQuotientMap q := tor_quot r
  refine ⟨h.lift g (factors f), fun x => ?_⟩
  exact DFunLike.congr_fun (h.lift_comp g (factors f)) x

end Mimics.Sampling

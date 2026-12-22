module

public import Mimics.LiftHigh

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}

open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}

variable {F : SchwartzMap (Coordinates r) ℂ}

def indexLift (j : Fin M) (q : Fin r → Fin M) (v : Sites r) : Sites r :=
  fun i => (q i).val - (j.val:ℤ) + M*v i

def anchor (j : Fin M) (θ : ℝ) (q : Fin r → Fin M) : Coordinates r :=
  fun i => ((q i).val - (j.val:ℝ) + θ) / M

theorem index_inj (hm : 0 < M) (j : Fin M) (q : Fin r → Fin M) :
    Function.Injective (indexLift j q) := by
  intro u v he
  funext i
  have hi := congrFun he i
  simp only [indexLift,add_right_inj] at hi
  exact mul_left_cancel₀ (by exact_mod_cast hm.ne' : (M:ℤ) ≠ 0) hi

theorem index_range (hm : 0 < M) (j : Fin M) (q : Fin r → Fin M) (u : Sites r) :
    u ∈ Set.range (indexLift j q) ↔ rolled hm j u = q := by
  have he (i : Fin r) : rolled hm j u i = q i ↔
      ∃ v : ℤ, u i = (q i).val - (j.val:ℤ) + M*v := by
    rw [rolled,Thin.rotation,←residue_self hm (q i),residue_eq]
    simp only [residue_self]
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨v,by linarith⟩
    · rintro ⟨v,hv⟩
      exact ⟨v,by linarith⟩
  constructor
  · rintro ⟨v,hv⟩
    exact funext fun i => (he i).mpr ⟨v i,congrFun hv.symm i⟩
  · intro hu
    choose v hv using fun i => (he i).mp (congrFun hu i)
    exact ⟨v,funext fun i => (hv i).symm⟩

def perClass (ha : 0 < a) (hm : 0 < M) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ)
    (j : Fin M) (q : Fin r → Fin M) :=
  periodize (dilated F (a*M) (mul_pos ha (Nat.cast_pos.mpr hm))) (anchor j θ q)

theorem class_sum (ha : 0 < a) (hm : 0 < M) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ)
    (j : Fin M) (q : Fin r → Fin M) :
    HasSum (fun u => if rolled hm j u = q then F (Sampling.loc a θ u) else 0)
      (perClass ha hm θ F j q) := by
  let g := dilated F (a*M) (mul_pos ha (Nat.cast_pos.mpr hm))
  apply (index_inj hm j q).hasSum_iff (fun u hu => ite_eq_right (mt (index_range hm j q u).mpr hu)) |>.mp
  convert (series_bound (f:=g) (decayCost_nn g) (radial_bound g) (anchor j θ q)).hasSum using 1
  funext v
  change (if rolled hm j (indexLift j q v) = q then _ else (0:ℂ)) = _
  rw [ite_eq_left ((index_range hm j q _).mp ⟨v,rfl⟩)]
  unfold g
  rw [dilated_apply]
  congr 1
  ext i
  simp only [Sampling.loc,site,indexLift,Pi.smul_apply,Pi.add_apply,smul_eq_mul,anchor,vec]
  push_cast
  field_simp
  ring
  rfl

theorem select_sum (ha : 0 < a) (hm : 0 < M) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ)
    (j : Fin M) (z : Fin L → Fin M) :
    HasSum (fun u => (choices z (rolled hm j u):ℂ) * F (Sampling.loc a θ u))
      (∑ f : Fin r ↪ Fin L, perClass ha hm θ F j (z ∘ f)) := by
  classical
  have h := hasSum_sum (s:=univ) (fun (f : Fin r ↪ Fin L) _ => class_sum ha hm θ F j (z ∘ f))
  convert h using 1
  funext u
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have hc : choices z (rolled hm j u) =
      (univ.filter fun f : Fin r ↪ Fin L => rolled hm j u = z ∘ f).card := by
    rw [choices,Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    ext f; simp [eq_comm]
  rw [hc]

end Mimics.Quad

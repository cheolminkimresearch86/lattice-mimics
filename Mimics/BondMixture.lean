module

public import Mimics.BondExpansion

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
variable {v : α → ℝ} {a : β → ι → ℝ} {J : Edges ι → ℝ} {w : β → ℝ}
variable {f : β → (ι → Bool) → α}
def cellWeight (w : β → ℝ) (a : β → ι → ℝ) (J : Edges ι → ℝ) (z : β × Bonds ι) :=
  w z.1 * jointCost (a z.1) J z.2

theorem expand_E (ha : ∀ b i, 0 ≤ a b i) (hJ : ∀ e, 0 ≤ J e)
    (w : β → ℝ) (F : β → (ι → Bool) → Bonds ι → ℝ) :
    E (cellWeight w a J) (fun z => E (trials (mobile (a z.1) z.2)) (fun x => F z.1 x z.2)) =
    E w (fun b => E (gibbs (a b) J) (fun x => E (trials (bonds J x)) (F b x))) := by
  simp only [E,cellWeight,Fintype.sum_prod_type,mul_assoc,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← mul_assoc (gibbs _ _ _),bond_factor (ha _) hJ,mul_assoc]

def Gives (v : α → ℝ) (w : β → ℝ) (a : β → ι → ℝ) (J : Edges ι → ℝ)
    (f : β → (ι → Bool) → α) :=
  ∀ F, E w (fun b => E (gibbs (a b) J) (fun x => F (f b x))) = E v F

theorem give_source (ha : ∀ b i, 0 ≤ a b i) (hJ : ∀ e, 0 ≤ J e) (hg : Gives v w a J f)
    (F : α → ℝ) :
    E (cellWeight w a J) (fun z => E (trials (mobile (a z.1) z.2)) (fun x => F (f z.1 x))) = E v F := by
  rw [expand_E ha hJ w (fun b x _ => F (f b x))]
  simp_rw [constE (trials_law (bonds_prob hJ _))]
  exact hg F

def bond_exposure (hv : Law v) (hw : ∀ b, 0 ≤ w b) (ha : ∀ b i, 0 ≤ a b i)
    (hJ : ∀ e, 0 ≤ J e) (hg : Gives v w a J f) : Exposure (β × Bonds ι) ι v where
  w := cellWeight w a J
  hw := by
    refine ⟨fun z => mul_nonneg (hw _) (jointCost_nn (ha _) hJ _),?_⟩
    have hh := give_source ha hJ hg (fun _ => 1)
    simp_rw [constE (trials_law (mob_prob (ha _) _)),constE hv] at hh
    simpa [E] using hh
  p z := mobile (a z.1) z.2
  hp z := mob_prob (ha _) _
  read z := f z.1
  source := give_source ha hJ hg

end Mimics.Cuts

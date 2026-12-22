module

public import Mimics.ProjectionTail

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

def E (w f : α → ℝ) := ∑ x, w x * f x
def Pr (w : α → ℝ) (A : α → Prop) := E w fun x => if A x then 1 else 0
structure Law (w : α → ℝ) : Prop where
  nn : ∀ x, 0 ≤ w x
  norm : ∑ x, w x = 1

variable {w : α → ℝ} {f g : α → ℝ}
theorem monoE (hw : Law w) (h : ∀ x, f x ≤ g x) : E w f ≤ E w g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw.nn _)

theorem constE (hw : Law w) (c : ℝ) : E w (fun _ => c) = c := by
  rw [E,← sum_mul,hw.norm,one_mul]

theorem subE (w f g : α → ℝ) : E w (fun x => f x - g x) = E w f - E w g := by
  simp [E,mul_sub,sum_sub_distrib]

theorem sumE {ι : Type} (w : α → ℝ) (s : Finset ι) (f : ι → α → ℝ) :
    E w (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, E w (f i) := by
  simp only [E,mul_sum]
  exact sum_comm

theorem mulE (w : α → ℝ) (c : ℝ) (f : α → ℝ) :
    E w (fun x => c * f x) = c * E w f := by
  rw [E,E,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem pr_eq (w : α → ℝ) (A : α → Prop) [DecidablePred A] :
    Pr w A = ∑ x with A x, w x := by simp [Pr,E,sum_filter]

theorem monoPr (hw : Law w) {A B : α → Prop} (h : ∀ x, A x → B x) : Pr w A ≤ Pr w B := by
  apply monoE hw
  intro x
  split_ifs with ha hb <;> first | norm_num; tauto | grind

theorem badPr (hw : Law w) (A B C : α → Prop)
    (h : ∀ x, ¬ B x → ¬ C x → ¬ A x) : Pr w A ≤ Pr w B + Pr w C := by
  unfold Pr E
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw.nn _)
  specialize h x
  dsimp only
  split_ifs <;> norm_num; tauto

theorem unionPr {ι : Type} (hw : Law w) (s : Finset ι) (A : ι → α → Prop) :
    Pr w (fun x => ∃ i ∈ s, A i x) ≤ ∑ i ∈ s, Pr w (A i) := by
  unfold Pr
  rw [← sumE w s (fun i x => if A i x then 1 else 0)]
  apply monoE hw
  intro x
  have h (i : ι) (_ : i ∈ s) : (0:ℝ) ≤ if A i x then 1 else 0 := by split <;> norm_num
  split
  next ha =>
    obtain ⟨i,hi,he⟩ := ha
    exact (ite_eq_left he : (if A i x then (1:ℝ) else 0) = 1).symm.le.trans
      (single_le_sum h hi)
  next => exact sum_nonneg h

def tensor [DecidableEq ι] (p : ι → α → ℝ) (x : ι → α) := ∏ i, p i (x i)
variable [DecidableEq ι]
theorem tensor_law {p : ι → α → ℝ} (hp : ∀ i, Law (p i)) : Law (tensor p) := by
  refine ⟨fun x => prod_nonneg fun i _ => (hp i).nn _,?_⟩
  unfold tensor
  rw [← Fintype.prod_sum (κ:=fun _ => α) p]
  exact prod_eq_one fun i _ => (hp i).norm

theorem tensor_E (p f : ι → α → ℝ) :
    E (tensor p) (fun x => ∏ i, f i (x i)) = ∏ i, E (p i) (f i) := by
  simp only [E,tensor,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ:=fun _ => α) (fun i b => p i b*f i b)).symm

theorem tensor_map (p : ι → α → ℝ) (q : ι → β → ℝ) (g : α → β)
    (h : ∀ i b, ∑ a with g a = b, p i a = q i b) (F : (ι → β) → ℝ) :
    E (tensor p) (fun x => F (g ∘ x)) = E (tensor q) F := by
  unfold E
  rw [← sum_fiberwise univ (fun x => g ∘ x)]
  refine sum_congr rfl fun y _ => ?_
  rw [show tensor q y = ∑ x with g ∘ x = y, tensor p x by
        simp only [tensor,← h,sum_filter]
        rw [Fintype.prod_sum (κ:=fun _ => α)]
        simp only [Fintype.prod_ite_zero,funext_iff,Function.comp_apply],sum_mul]
  exact sum_congr rfl fun x hx => by dsimp only; rw [(mem_filter.mp hx).2]

end Mimics.Cuts

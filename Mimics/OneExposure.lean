module

public import Mimics.FlipTail

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {β ι γ α : Type} [Fintype β] [Fintype ι] [DecidableEq ι] [Fintype γ] [Fintype α]
def mix (w : β → ℝ) (q : β → γ → ℝ) (x : β × γ) := w x.1 * q x.1 x.2
theorem mixE (w : β → ℝ) (q : β → γ → ℝ) (F : β × γ → ℝ) :
    E (mix w q) F = E w (fun b => E (q b) (fun y => F (b,y))) := by
  simp only [E,Fintype.sum_prod_type,mix,mul_assoc,mul_sum]

theorem mix_law {w : β → ℝ} {q : β → γ → ℝ} (hw : Law w) (hq : ∀ b, Law (q b)) :
    Law (mix w q) :=
  ⟨fun x => mul_nonneg (hw.nn _) ((hq _).nn _),by
    rw [Fintype.sum_prod_type]; simpa only [mix,← mul_sum,(hq _).norm,mul_one] using
      (show ∑ b, w b*(∑ y, q b y) = 1 by simp_rw [(hq _).norm,mul_one];exact hw.norm)⟩

structure Exposure (β ι : Type) [Fintype β] [Fintype ι] [DecidableEq ι] (v : α → ℝ) where
  w : β → ℝ
  hw : Law w
  p : β → ι → ℝ
  hp : ∀ b, Prob (p b)
  read : β → (ι → Bool) → α
  source : ∀ F : α → ℝ, E w (fun b => E (trials (p b)) (fun y => F (read b y))) = E v F

abbrev Draw (β ι : Type) := β × (ι → Bool × Bool)
variable {v : α → ℝ} (B : Exposure β ι v) (s : β → ι → ℝ)
def base := mix B.w (fun b => trials (B.p b))
def joint := mix B.w (fun b => coupled (B.p b) (s b))
def old (x : Draw β ι) := B.read x.1 (Prod.fst ∘ x.2)
def new (x : Draw β ι) := B.read x.1 (Prod.snd ∘ x.2)
def risk (x : β × (ι → Bool)) := likelihood (B.p x.1) (s x.1) x.2

theorem base_law : Law (base B) := mix_law B.hw fun b => trials_law (B.hp b)
theorem joint_law (hs : ∀ b i, 0 ≤ s b i) : Law (joint B s) :=
  mix_law B.hw fun b => coupled_law (B.hp b) (hs b)
theorem original_E (F : α → ℝ) : E (joint B s) (fun x => F (old B x)) = E v F := by
  rw [joint,mixE,← B.source F]
  exact sum_congr rfl fun b _ => congrArg (B.w b * ·) (original _ (s b) (fun y => F (B.read b y)))

theorem tilted_E (F : α → ℝ) :
    E (joint B s) (fun x => F (new B x)) =
    E (base B) (fun x => risk B s x * F (B.read x.1 x.2)) := by
  rw [joint,mixE,base,mixE]
  exact sum_congr rfl fun b _ => congrArg (B.w b * ·) (change (B.hp b) (s b) (fun y => F (B.read b y)))

theorem fixed_exposure (hs : ∀ b i, 0 ≤ s b i) (F : β → ℝ) :
    E (joint B s) (fun x => F x.1) = E B.w F := by
  rw [joint,mixE]
  simp_rw [constE (coupled_law (B.hp _) (hs _))]

theorem cross_E (t : β → ι → ℝ) (hs : ∀ b i, 0 ≤ s b i) (ht : ∀ b i, 0 ≤ t b i)
    {K : ℝ} (hk : ∀ b, (∑ i, s b i * t b i / 4) ≤ K) :
    E (base B) (fun x => risk B s x * risk B t x) ≤ exp K := by
  rw [base,mixE]
  exact (monoE B.hw (g:=fun _ => exp K) fun b =>
    (LR_cross (B.hp b) (hs b) (ht b)).trans (exp_le_exp.mpr (hk b))).trans (constE B.hw _).le

end Mimics.Cuts

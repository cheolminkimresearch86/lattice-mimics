module
public import Mimics.SignedTags
@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts
open scoped Classical
set_option maxHeartbeats 800000
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
variable {v : α → ℝ} {a : β → ι → ℝ} {J : Edges ι → ℝ} {w : β → ℝ}
variable {f : β → (ι → Bool) → α}

abbrev State (β ι : Type) := (β × (ι → Bool)) × Bonds ι
def mass (w : β → ℝ) (a : β → ι → ℝ) (J : Edges ι → ℝ) : State β ι → ℝ :=
  mix (mix w fun b => gibbs (a b) (rate J)) (fun z => trials (tag J z.2))
def cond (a : β → ι → ℝ) (r : State β ι) := refresh (a r.1.1) r.1.2 r.2

theorem splitE (ha : ∀ b i, 0 ≤ a b i) (w : β → ℝ) (J : Edges ι → ℝ)
    (F : β → (ι → Bool) → Bonds ι → ℝ) :
    E (mass w a J) (fun r => E (trials (cond a r)) (fun z => F r.1.1 z r.2)) =
    E w (fun b => E (gibbs (a b) (rate J)) (fun z => E (trials (tag J z)) (F b z))) := by
  rw [mass,mixE,mixE]
  refine sum_congr rfl fun b _ => congrArg (w b * ·) ?_
  simp only [E,mul_sum,cond]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp_rw [← mul_assoc, tag_balance (J:=J) (ha b)]
  rw [← sum_mul,← mul_sum,(trials_law (prob_refresh (ha _) z y)).norm,mul_one]

theorem mass_source (ha : ∀ b i, 0 ≤ a b i) (hg : Gives v w a (rate J) f) (F : α → ℝ) :
    E (mass w a J) (fun r => E (trials (cond a r)) (fun z => F (f r.1.1 z))) = E v F := by
  rw [splitE ha w J (fun b z _ => F (f b z))]
  simp_rw [constE (trials_law (tag_prob _ _))]
  exact hg F

def signedExposure (hv : Law v) (hw : ∀ b, 0 ≤ w b) (ha : ∀ b i, 0 ≤ a b i)
    (hg : Gives v w a (rate J) f) : Exposure (State β ι) ι v where
  w := mass w a J
  hw := by
    refine ⟨fun r => mul_nonneg (mul_nonneg (hw _) ?_) ((trials_law (tag_prob _ _)).nn _),?_⟩
    · unfold gibbs
      apply mul_nonneg
      · exact prod_nonneg fun i _ => by unfold fac;split; exact ha _ _;exact zero_le_one
      · exact prod_nonneg fun e _ => by unfold fac;split; simp [rate,(exp_pos _).le];exact zero_le_one
    have h := mass_source ha hg (fun _ => 1)
    unfold cond at h
    simp_rw [constE (trials_law (prob_refresh (ha _) _ _)),constE hv] at h
    simpa [E] using h
  p := cond a
  hp r := prob_refresh (ha _) _ _
  read r := f r.1.1
  source := mass_source ha hg
end Mimics.Seven

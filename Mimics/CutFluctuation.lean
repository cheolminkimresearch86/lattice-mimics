module

public import Mimics.WeightedCut

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 450000

open Mimics.Cycle
variable {M L D : ℕ} {w : ℕ → ℝ} {ρ u : ℝ}
variable {β ι : Type} [Fintype β] [Fintype ι] [DecidableEq ι]
variable (B : Exposure β ι (prob M L)) (s : β → ι → ℝ) (a : ℕ) (R : β → ι → Finset ℕ)

theorem lemma_7_3 (hm : 0 < M) (he : M%2 = 0) (hl : L ≤ M) (hD : D ≤ M)
    (hs : ∀ b i, 0 ≤ s b i) (hr : ∀ b, Pairs D (R b)) (hw : W D w)
    (ρ : ℝ) (hu : 0 ≤ u) :
    Pr (joint B s) (fun x => V D w + |rate M L-ρ| * total D w + u*√(energy D w) <
      |dot D w (err B s a D R ρ x)|) ≤ 4*exp (-(u^2)/32) := by
  have hj := joint_law B s hs
  rcases hu.eq_or_lt with rfl|hu
  · refine (monoE hj (g:=fun _ => 1) (fun x => ?_)).trans ?_
    · split <;> norm_num
    · rw [constE hj]; norm_num
  have hd : 0 ≤ energy D w := sum_nonneg fun _ _ => sq_nonneg _
  rcases hd.eq_or_lt with h|hd
  · have heq (j : ℕ) (hj' : j ∈ range D) : w j = 0 := sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (s:=range D) (f:=fun i => w i ^ 2)
        (fun _ _ => sq_nonneg _)).mp h.symm j hj')
    have hz (f : ℕ → ℝ) : dot D w f = 0 :=
      sum_eq_zero fun i hi => by rw [heq i hi,zero_mul]
    have hn : 0 ≤ V D w := sum_nonneg fun i _ => le_max_right _ _
    have ht : 0 ≤ total D w := sum_nonneg fun i _ => hw.1 i
    have hx : ¬ (V D w + |rate M L-ρ| * total D w + u*√(energy D w) < |(0:ℝ)|) := by
      rw [abs_zero,not_lt]; positivity
    simp only [Pr,hz,hx,↓reduceIte,constE hj]
    positivity
  let d := energy D w
  let K := V D w + |rate M L-ρ| * total D w
  let F := fun T : Finset (Fin M) => K + u*√d/2 < |center D w ρ (A a D T)|
  let G := fun x : Draw β ι => u*√d/2 <
    |noise (fun i => delta (B.p x.1 i) (s x.1 i)) (coeff (R x.1) w) (flipUp ∘ x.2)|
  have hf : Pr (joint B s) (fun x => F (old B x)) ≤ 2*exp (-(u^2)/32) := by
    classical
    unfold Pr
    rw [original_E B s (fun T => if F T then 1 else 0)]
    exact old_tail hm he hl a hD hw hu hd ρ
  have hg : Pr (joint B s) G ≤ 2*exp (-(u^2)/4) := by
    unfold Pr joint
    rw [mixE]
    refine (monoE B.hw (g:=fun _ => 2*exp (-(u^2)/4)) ?_).trans (constE B.hw _).le
    intro b
    exact flip_tail (z:=coeff (R b) w) (B.hp b) (hs b) hd (coeff_sq (hr b) w) hu.le
  refine (badPr hj _ (fun x => F (old B x)) G ?_).trans ((add_le_add hf hg).trans ?_)
  · intro x ha hb
    dsimp only [F,K,G,d] at ha hb
    rw [not_lt] at ha hb
    rw [err_eq B s a D R hr,not_lt]
    exact (abs_add_le _ _).trans (by linarith only [ha,hb])
  · have ht : exp (-(u^2)/4) ≤ exp (-(u^2)/32) := exp_le_exp.mpr (by nlinarith)
    linarith only [ht]

end Mimics.Cuts

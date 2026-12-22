module

public import Mimics.FreeCharge

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
open Mimics.Cycle
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M L : ℕ} (G : Blocks ι M)
abbrev Scene (M : ℕ) (ι : Type) := Finset (Fin M) × Bonds ι
def available (z : Scene M ι) := mobile (fugacity G z.1) z.2
def countMix (I : Finset ι) (j : ι → ι) (T : Finset (Fin M)) :=
  ((mixedSet G I j (cold G T) (orient G T)).card:ℝ)

variable (hm : 0 < M) (hl : L ≤ M)
theorem supply_bound (h : Sparse G) (I : Finset ι) (j : ι → ι)
    (hj : ∀ i ∈ I, G.pos (j i) = G.pos i+256)
    {c l : ℝ} (hc : 0 < c) (hi : I.card ≤ l) :
    Pr (cycleExposure G hm hl (interaction G)).w
      (fun z => supply I (floorP (c/96)) (available G z) < c*l/4) ≤
    Pr (prob M L) (fun U => countMix G I j U < c*l) + 3*exp (-(c*l)/16) := by
  let B := cycleExposure G hm hl (interaction G)
  let d := c/96
  let t := c*l
  have hd : 0 < d := by unfold d; positivity
  have hn : 0 ≤ l := (Nat.cast_nonneg _).trans hi
  have ht : 0 ≤ t := mul_nonneg hc.le hn
  let F := fun T x y => let S := mixedSet G I j T x; (S.card:ℝ) < t ∨ (S.card:ℝ)/4 ≤ fee S y
  let fail := fun z : Scene M ι => supply I (floorP d) (available G z) < t/4
  let O := fun z : Scene M ι × (ι → Bool) => F z.1.1 z.2 z.1.2
  let R := fun (K : Finset ι) (z : Scene M ι × (ι → Bool)) =>
    t/8 ≤ surprises K (available G z.1) d z.2
  have hr (K : Finset ι) (hk : (K.card:ℝ) ≤ l) :
      Pr (base B) (R K) ≤ exp (-t/16) := by
    rw [Pr,base,mixE]
    refine (monoE B.hw (g:=fun _ => exp (-t/16)) ?_).trans (constE B.hw _).le
    intro z
    refine (rare_count (B.hp z) K hd (t/8)).trans (exp_le_exp.mpr ?_)
    unfold d t
    nlinarith
  have ho : Pr (base B) O ≤ Pr (prob M L) (fun U => countMix G I j U < t) + exp (-t/16) := by
    let f := fun T x y => ind (F T x y)
    change E (base B) (fun z => f z.1.1 z.2 z.1.2) ≤ _
    rw [expand_joint G hm hl (interaction G) f]
    have ha := prob_law hm hl
    rw [← constE ha (exp (-t/16)),Pr,E,E,E,← sum_add_distrib]
    refine sum_le_sum fun U _ => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (ha.nn _)
    let S := mixedSet G I j (cold G U) (orient G U)
    change E _ (fun y => ind ((S.card:ℝ)<t ∨ (S.card:ℝ)/4 ≤ fee S y)) ≤
      (if countMix G I j U < t then 1 else 0) + _
    split
    next =>
      have hv := trials_law (bonds_prob (interaction G) (orient G U))
      exact (monoE hv (g:=fun _ => 1) fun _ => ind_le _).trans ((constE hv 1).le.trans
        (le_add_of_nonneg_right (exp_pos _).le))
    next hh =>
      change ¬ (S.card:ℝ) < t at hh
      simp only [hh,false_or,zero_add]
      exact (fees G h S (orient G U)).trans (exp_le_exp.mpr (by linarith))
  have he : Pr B.w fail = Pr (base B) (fun z => fail z.1) := by
    rw [Pr,Pr,base,mixE];symm
    refine sum_congr rfl fun z _ => congrArg (B.w z * ·) ?_
    exact constE (trials_law (B.hp z)) (ind (fail z))
  change Pr B.w fail ≤ _
  rw [he]
  have hh := base_law B
  refine (badPr hh _ O (fun z => R I z ∨ R (I.image j) z) ?_).trans ?_
  · intro z hn1 hn2 hx
    dsimp only [O,F,R,fail] at hn1 hn2 hx
    rw [not_or] at hn1 hn2
    have hx' := charge_sum G h I j hj z.1.1 z.2 z.1.2 hd
    dsimp only at hx'
    unfold available at hx hn2
    linarith [hn1.1,hn1.2,hn2.1,hn2.2]
  · have hu := (badPr hh (fun z => R I z ∨ R (I.image j) z) (R I) (R (I.image j))
        (fun _ a b => not_or.mpr ⟨a,b⟩)).trans
        (add_le_add (hr I hi) (hr (I.image j) ((Nat.cast_le.mpr card_image_le).trans hi)))
    apply (add_le_add ho hu).trans
    unfold t; linarith

end Mimics.Cuts

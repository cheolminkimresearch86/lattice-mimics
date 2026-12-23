module
public import Mimics.SevenFees
public import Mimics.SevenWords
@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts Mimics.Cycle
open scoped Classical
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M L : ℕ} (G : Blocks ι M)
abbrev Scene (M : ℕ) (ι : Type) := State (Finset (Fin M)) ι
def reserve := 1/(1+exp 10)
theorem reserve_pos : 0 < reserve := by unfold reserve;positivity
def available (z : Scene M ι) := cond (fugacity G) z
def liveSet (I : Finset ι) (T : Finset (Fin M)) := I.filter (Eligible G T)

omit [Fintype ι] [DecidableEq ι] in
theorem usable_at (hs : Sparse G) (z : Scene M ι) (hc : Canon G z.1.1)
    (i : ι) (hi : Eligible G z.1.1 i) (he : ¬incident z.2 i) :
    usable reserve (available G z i) := by
  obtain ⟨hl,hu⟩ := uniform_price G i hs z.1.1 hc hi
  rw [available,cond,refresh,ite_eq_right he,fugacity,ite_eq_left hi]
  have ht := exp_le_exp.mpr (show -force G z.1.1 i ≤ 10 by linarith)
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)] at ht
  have hu' := exp_le_exp.mpr hu
  unfold usable reserve
  constructor <;> field_simp <;> linarith

theorem charge (hs : Sparse G) (I : Finset ι) (U : Finset (Fin M)) (y : Bonds ι) :
    ((liveSet G I U).card:ℝ) ≤
      supply I reserve (available G ((cold G U,orient G U),y)) + 2*fee (liveSet G I U) y := by
  let S := liveSet G I U
  let z : Scene M ι := ((cold G U,orient G U),y)
  have hh : ∑ _i ∈ S, (1:ℝ) ≤ ∑ i ∈ S, (ind (usable reserve (available G z i)) + ind (incident y i)) := by
    refine sum_le_sum fun i hi => ?_
    by_cases he : incident y i
    · simpa [ind,he] using ind_nn (usable reserve (available G z i))
    have hu := usable_at G hs z (cold_canon G U) i
      (by dsimp [z,cold];rw [eligible_turn];exact (mem_filter.mp hi).2) he
    simp [ind,hu,he]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (add_le_add (slot_mono (filter_subset _ _) _ _) (count_incident S y))

theorem supply_bound (hm : 0<M) (hl : L≤M) (hs : Sparse G) (I : Finset ι) (t : ℝ) :
    Pr (cycleExposure G hm hl).w (fun z => supply I reserve (available G z) < t/2) ≤
    Pr (prob M L) (fun U => ((liveSet G I U).card:ℝ) < t) + exp (-t/8) := by
  let fail : Scene M ι → Prop := fun z => supply I reserve (available G z) < t/2
  let F := fun (T : Finset (Fin M)) (x : ι → Bool) =>
    Pr (trials (tag (coupling G) x)) (fun y => fail ((T,x),y))
  have he : Pr (cycleExposure G hm hl).w fail =
      E (prob M L) (fun U => F (cold G U) (orient G U)) := by
    change E (mass (anchor G L) (fugacity G) (coupling G)) (fun z => if fail z then 1 else 0) = _
    rw [mass,mixE,mixE]
    exact orbit_E G hm hl F
  have hw := prob_law hm hl
  change Pr (cycleExposure G hm hl).w fail ≤ _
  rw [he,← constE hw (exp (-t/8)),Pr,E,E,E,← sum_add_distrib]
  refine sum_le_sum fun U _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw.nn _)
  let S := liveSet G I U
  have hq := trials_law (tag_prob (coupling G) (orient G U))
  split
  next =>
    refine (monoE hq (g:=fun _ => 1) ?_).trans ((constE hq 1).le.trans
      (le_add_of_nonneg_right (exp_pos _).le))
    intro y;split <;> norm_num
  next h =>
    rw [zero_add]
    refine (monoPr hq ?_).trans ((fees G hs S (orient G U)).trans (exp_le_exp.mpr (by unfold S;linarith)))
    intro y hy
    unfold fail at hy
    unfold S
    linarith [charge G hs I U y]
end Mimics.Seven

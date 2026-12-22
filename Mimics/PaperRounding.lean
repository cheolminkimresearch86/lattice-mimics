module

public import Mimics.SharpVariation
public import Mimics.InnerRound

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000
open MeasureTheory
variable {R T A a b : ℝ} {h f : ℝ → ℝ} {Y U Z : List ℝ}
variable {N M n K : ℕ} {ρ : ℝ} {S : Finset ℤ}

/-- Pair the three pieces with the density including the two added constants. -/
def adjustedPair (h f : ℝ → ℝ) (T R a b : ℝ) :=
  (∫ z in -(T/2)..-R, (h z+a)*f z) + (∫ z in -R..R, h z*f z) +
    (∫ z in R..(T/2), (h z+b)*f z)

theorem three_pieces (hr : 0 ≤ R) (ht : R ≤ T/2)
    (hy : Rounded (-(T/2)) (-R) (fun u => h u+a) Y)
    (hu : Rounded (-R) R h U) (hz : Rounded R (T/2) (fun u => h u+b) Z)
    (hf : Continuous f) (hv : Variation (-(T/2)) (T/2) f A) :
    |evalRoots (Y++U++Z) f - adjustedPair h f T R a b| ≤ A := by
  obtain ⟨g,hg,hg'⟩ := hv
  have h1 := hy.2 f g hf (hg.sub le_rfl (by linarith))
  have h2 := hu.2 f g hf (hg.sub (by linarith) ht)
  have h3 := hz.2 f g hf (hg.sub (by linarith) le_rfl)
  rw [eval_append,eval_append,adjustedPair]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith only [h1,h2,h3,hg']

/-- The exact coefficient 16 of the manuscript for the median displacement
against σ + τ, simultaneously with the budget against σ used in the tests. -/
theorem paper_rounding (hn : (2:ℝ) ≤ N) (he : M=N^7)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hp : ExteriorPos N n K ρ S) (ht : radius n K < M/2) :
    let R := radius n K
    let h := sigma N n K ρ S
    ∃ a b : ℝ, 0 ≤ a ∧ a*(M/2-R) < 2 ∧ 0 ≤ b ∧ b*(M/2-R) < 2 ∧
    ∃ Y Z : List ℝ, OutsideLists R M Y Z ∧
      Budgeted (-(M/2:ℝ)) (M/2) h (completeRoots n K S Y Z) 4 ∧
      ∀ x : ℝ, let f := fun z => paperLog N M (x-z)
        |evalRoots (completeRoots n K S Y Z) f - adjustedPair h f M R a b| ≤ 16*log N := by
  have hi := sigma_int hm n K S
  obtain ⟨a,ha,ha',Y,_,hy,hy',hl⟩ := spread_mass (neg_lt_neg ht) (hi _ _)
    (fun _ hz => (sigma_pos hp (lt_abs.mpr (Or.inr (by linarith [hz.2])))).le)
  obtain ⟨b,hb,hb',Z,_,hz,hz',hr⟩ := spread_mass ht (hi _ _)
    (fun _ hv => (sigma_pos hp (lt_abs.mpr (Or.inl hv.1))).le)
  have hh := inner_rounded hm n K S
  have h1 := join_budget (neg_le_neg ht.le) (by linarith [positive_radius n K] :
    -radius n K ≤ radius n K) (hi _ _) (hi _ _) hl hh.exact
  have h2 := join_budget (show -(M/2:ℝ) ≤ radius n K by linarith [positive_radius n K])
    ht.le (hi _ _) (hi _ _) h1 hr
  rw [show (2:ℝ)+0+2=4 by norm_num] at h2
  rw [neg_sub_neg] at ha'
  refine ⟨a,b,ha,ha',hb,hb',Y,Z,⟨hy,hz⟩,h2,fun x => ?_⟩
  apply three_pieces (positive_radius n K).le ht.le hy' hh hz' _ (paper_variation hn he x)
  subst M
  exact (paper_log_cont hn).comp (continuous_const.sub continuous_id)

end Mimics.Endpoint

module

public import Mimics.GridOptions

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Stability
set_option maxHeartbeats 800000

variable {a B b : ℝ} {ha : 0 < a} {P Q : Measure Counts} {r m : ℕ}

def Trial (ha : 0 < a) (B : ℝ) (m : ℕ) (Q : Measure Counts) : Prop :=
  IsProbabilityMeasure Q ∧
  ((∃ θ, Through B (fixed ha θ Q) m) ∨
    ∃ J, JointLaw J ∧ Q = J.map Prod.snd ∧ Through B (physical ha J) m ∧
      (Invariant (physical ha J) ∨ ProductPhase J))

theorem aligned (hB : 0 < B) (hq : Trial ha B m Q) (hr : 0 < r) (hm : 2*r ≤ m) :
    AtOrder B (fixed ha 0 Q) r := by
  rcases hq.2 with ⟨θ,h⟩ | ⟨J,hj,rfl,h,hs⟩
  · have he : fixed ha 0 Q = (fixed ha θ Q).map (move (-(a*θ))) := by
      rw [fixed,fixed,Measure.map_map (move _).measurable (embedding_grid ha θ).measurable]
      congr 1
      funext N
      change _ = (grid ha θ N).translate _
      rw [translate_grid,neg_div,mul_div_cancel_left₀ _ ha.ne',add_neg_cancel]
    rw [he]
    exact order_move (h r hr (by omega)) _
  · exact ((lemma_3_1.2 a B ha hB r hr J hj
      (fun n hn hu => h n hn (hu.trans hm))).2.2.2 hs).2

theorem recenter (hB : 0 < B) (hq : Trial ha B m Q) (hr : 0 < r) (hm : 2*r ≤ m) (k : ℤ) :
    AtOrder B (fixed ha 0 (Q.map (shift k))) r := by
  have he : fixed ha 0 (Q.map (shift k)) = (fixed ha 0 Q).map (move (-a*k)) := by
    have hg := (embedding_grid ha 0).measurable
    rw [fixed,fixed,Measure.map_map hg (show Measurable (shift k) from (translateIndices k).measurable),
      Measure.map_map (move _).measurable hg]
    exact congrArg (fun f => Q.map f) (funext (grid_shift ha 0 k))
  rw [he]
  exact order_move (aligned hB hq hr hm) _

theorem smaller {X : Measure Config} (hle : b ≤ B) (h : AtOrder B X r) :
    AtOrder b X r := fun F hf => h F ⟨hf.1,fun ξ hξ i => (hf.2 ξ hξ i).trans_le hle⟩

def Moment (Q : Measure Counts) (r : ℕ) (C : ℝ) : Prop :=
  ∀ j : ℤ, Integrable (fun N => (N j:ℝ)^r) Q ∧ (∫ N, (N j:ℝ)^r ∂Q) ≤ C

theorem moment [IsProbabilityMeasure Q] (hr : 0 < r) (h : AtOrder B (fixed ha 0 Q) r)
    (g : Envelope B 1) : Moment Q r (momentCap g r) := by
  have : IsProbabilityMeasure (fixed ha 0 Q) :=
    (Measure.isProbabilityMeasure_map_iff (embedding_grid ha 0).measurable.aemeasurable).mpr inferInstance
  intro j
  let x := site a 0 j
  obtain ⟨hi,hu⟩ := ordinary_moment hr h g x x (by linarith)
  have hh := (embedding_grid ha 0).integrable_map_iff.mp hi
  rw [fixed,(embedding_grid ha 0).integral_map] at hu
  simp only [Set.Icc_self,Function.comp_def,x,Config.realCount,Config.count_singleton,grid_at,
    ENNReal.toReal_natCast] at hu hh
  exact ⟨hh,hu⟩

abbrev Law := ProbabilityMeasure Counts

structure TestSequence (a B : ℝ) (A D : ℕ → ℝ) (μ : ℕ → Law) : Prop where
  pos : ∀ n, 0 < A n
  spacing : Tendsto A atTop (𝓝 a)
  band : Tendsto D atTop (𝓝 B)
  match_order : ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop, AtOrder (D n) (fixed (pos n) 0 (μ n)) r

def Bounds (μ : ℕ → Law) : Prop :=
  ∀ r : ℕ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, Moment (μ n) r C

theorem sequence_bounds {A D : ℕ → ℝ} {μ : ℕ → Law} (hB : 0 < B)
    (h : TestSequence a B A D μ) : Bounds μ := by
  intro r hr
  obtain ⟨_,g,_⟩ := envelope_exists (half_pos hB) 1
  refine ⟨momentCap g r,by unfold momentCap; have := g.mass_nn; positivity,?_⟩
  filter_upwards [h.match_order r hr,h.band.eventually (le_mem_nhds (half_lt_self hB))] with n hn hb
  exact moment hr (smaller hb hn) g

end Mimics.Stability

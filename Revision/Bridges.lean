module
public import Mimics.AlignmentBridge
public import Mimics.SlackExample
public import Mimics.CutFluctuation
@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Real Finset
namespace Mimics
set_option maxHeartbeats 900000
open Alignment

/-- Lemma 2.2 on an arbitrary sample space. No measurability of H with respect
to the observed configuration alone is required. -/
theorem bessel_on_space {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a B : ℝ} {r : ℕ}
    (ha : 0 < a) (hB : 0 < B) (hr : 0 < r)
    {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Ω → Config, Measurable X →
      Through B (P.map X) (2*r) → ∀ H : Ω → ℂ, MemLp H 2 P →
        (∀ n, Integrable (fun ω => H ω * centered F (loc a 0 n) (X ω)) P) ∧
        Summable (fun n => ‖∫ ω, H ω * centered F (loc a 0 n) (X ω) ∂P‖^2) ∧
        (∑' n, ‖∫ ω, H ω * centered F (loc a 0 n) (X ω) ∂P‖^2) ≤
          C * ∫ ω, ‖H ω‖^2 ∂P := by
  obtain ⟨_,g,_⟩ := envelope_exists hB 1
  refine ⟨besselCost a g F,besselCost_nn _ _ _,?_⟩
  intro X hx h H hH
  have mp : MeasurePreserving X P (P.map X) := ⟨hx,rfl⟩
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have h1 := h r hr (by omega)
  have h2 := h (r+r) (by omega) (by omega)
  refine ⟨?_,any_multiplier hx ha hB hr h1 h2 g hf 0 hH⟩
  intro n
  exact hH.integrable_mul ((centered_L2 hB hr h1 h2 F (loc a 0 n)).comp_measurePreserving mp)

namespace Scalar
open Parity Mimics.Cycle
variable {M : ℕ}

/-- No equality between the small weights away from the spike. -/
theorem arbitrary_spread (hM : 4 ∣ M) (i : Fin M) (hi : i.val%2 = 1)
    (w : Fin M → ℝ) (hc : OnComplement (evens M) w) (hn : ∑ j, w j = 1)
    (hw : w i = 1-exp (-(M:ℝ))) :
    let ε := exp (-(M:ℝ))
    let D := M/4
    oddCount (evens M) = 0 ∧ 2*D + M/2 = M ∧
    (∃ v, (∀ j, 0 < v j) ∧ Match D w v) ∧
    ∀ v, (∀ j, 0 ≤ v j) → Match D w v →
      (∑ j ∈ evens M, v j) ≤ 2*ε/(1-cos (2*π/M)) ∧
      2*ε/(1-cos (2*π/M)) ≤ (M:ℝ)^2 * ε / 4 := by
  intro ε D
  have h4 : 4 ≤ M := by omega
  have hall (j : Fin M) : 0 ≤ w j := by
    by_cases hj : j ∈ evens M
    · exact le_of_eq (hc.1 _ hj).symm
    · exact (hc.2 _ hj).le
  have ho : i ∉ evens M := by simp [even_mem,hi]
  refine ⟨even_count M,by dsimp [D];omega,?_,?_⟩
  · exact transfer (by omega) hc (by rw [even_count];dsimp [D];omega)
  · intro v hv h
    exact loss_transfer (by omega) (by dsimp [D];omega) ho hall hn hw (exp_pos _).le hv h
end Scalar

namespace Cuts
open Mimics.Cycle
variable {M L D : ℕ} {w : ℕ → ℝ} {u : ℝ}
def rises (D : ℕ) (w : ℕ → ℝ) :=
  w 0 + ∑ j ∈ range D, max (w (j+1)-w j) 0

theorem rises_eq_drops (hw : W D w) : rises D w = V D w := by
  have he (j : ℕ) : max (w j-w (j+1)) 0 =
      max (w (j+1)-w j) 0 - (w (j+1)-w j) := by
    rcases le_total (w j) (w (j+1)) with h|h
    · rw [max_eq_right (by linarith),max_eq_left (by linarith)];ring
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)];ring
  unfold rises V
  simp_rw [he]
  rw [sum_sub_distrib,sum_range_sub w,hw.2 D le_rfl]; ring

variable {β ι : Type} [Fintype β] [Fintype ι] [DecidableEq ι]
variable (B : Exposure β ι (prob M L)) (s : β → ι → ℝ) (a : ℕ) (R : β → ι → Finset ℕ)
theorem fluctuation_rises (hm : 0 < M) (he : M%2 = 0) (hl : L ≤ M) (hD : D ≤ M)
    (hs : ∀ b i, 0 ≤ s b i) (hr : ∀ b, Pairs D (R b)) (hw : W D w)
    (ρ : ℝ) (hu : 0 ≤ u) :
    Pr (joint B s) (fun x => rises D w + |rate M L-ρ| * total D w + u*√(energy D w) <
      |dot D w (err B s a D R ρ x)|) ≤ 4*exp (-(u^2)/32) := by
  rw [rises_eq_drops hw]
  exact lemma_7_3 B s a R hm he hl hD hs hr hw ρ hu
end Cuts
end Mimics

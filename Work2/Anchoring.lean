module

public import Work2.Phase
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

/-! Joint stationarity and anchoring. Translations by a half-integer leave the
phase unchanged and shift the sequence. Nonnegative sums can be rearranged
without a moment hypothesis. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Work2.Model

namespace Config

theorem prefix_translate (C : Config) (j k : ℤ) (t : ℝ) :
    (C.translate ((k:ℝ)/2)).count (Ico ((j:ℝ)/2) ((j:ℝ)/2+t)) =
      C.count (Ico (((j-k:ℤ):ℝ)/2) (((j-k:ℤ):ℝ)/2+t)) := by
  rw [count_translate]
  congr 1
  ext x
  change ((j:ℝ)/2 ≤ x+k/2 ∧ x+k/2 < j/2+t) ↔ _
  change _ ↔ (((j-k:ℤ):ℝ)/2 ≤ x ∧ x < ((j-k:ℤ):ℝ)/2+t)
  push_cast
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem phase_translate (C : Config) (k : ℤ) :
    (C.translate ((k:ℝ)/2)).phase = C.phase := by
  classical
  have hh (q : ℚ) : (C.translate ((k:ℝ)/2)).phaseHit q ↔ C.phaseHit q := by
    unfold phaseHit
    simp only [prefix_translate]
    constructor
    · rintro ⟨a,b,j,hj⟩
      exact ⟨a,b,j-k,hj⟩
    · rintro ⟨a,b,j,hj⟩
      exact ⟨a,b,j+k,by simpa using hj⟩
  simp only [phase, rawPhase, phaseCut, hh] <;> rfl

def encode (C : Config) : ℝ × (ℤ → ℕ) := (C.phase, C.occupation)

theorem measurable_encode : Measurable encode := measurable_phase.prodMk measurable_occupation

end Config

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem joint_stationary (hX : Measurable X) (hs : Stationary P X) (k : ℤ) :
    P.map (fun ω => ((X ω).phase, fun j => (X ω).occupation (j-k))) =
      P.map (fun ω => (X ω).encode) := by
  have hm : Measurable (fun ω => (X ω).translate ((k:ℝ)/2)) := (Config.measurable_translate _).comp hX
  have h := congrArg (Measure.map Config.encode) (hs ((k:ℝ)/2))
  rw [Measure.map_map Config.measurable_encode hm, Measure.map_map Config.measurable_encode hX] at h
  convert h using 2
  · funext ω
    apply Prod.ext
    · exact (Config.phase_translate _ _).symm
    · funext j
      exact (Config.occupation_translate _ _ _).symm
  · rfl

/-- Shift invariance transfers a statistic at every site to the origin even if
the phase is correlated with that statistic. The caller supplies the deterministic
periodization identity for the anchor. -/
theorem anchor_sum (hX : Measurable X) (hs : Stationary P X)
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) (g : (ℤ → ℕ) → ℝ≥0∞) (hg : Measurable g)
    (a : ℝ≥0∞) (ha : ∀ θ, ∑' j : ℤ, w (θ + (j:ℝ)/2) = a) :
    (∫⁻ ω, ∑' j : ℤ, w ((X ω).phase + (j:ℝ)/2) *
        g (fun i => (X ω).occupation (i+j)) ∂P) =
    a * ∫⁻ ω, g (X ω).occupation ∂P := by
  let F (j : ℤ) (z : ℝ × (ℤ → ℕ)) := w (z.1+(j:ℝ)/2) * g z.2
  have hF (j : ℤ) : Measurable (F j) :=
    (hw.comp (measurable_fst.add_const _)).mul (hg.comp measurable_snd)
  have hsh (j : ℤ) : Measurable (fun ω => ((X ω).phase, fun i : ℤ => (X ω).occupation (i+j))) :=
    (Config.measurable_phase.comp hX).prodMk (Measurable.of_eval (fun i =>
      ((measurable_pi_apply (i+j)).comp Config.measurable_occupation).comp hX))
  have he (j : ℤ) : (∫⁻ ω, F j ((X ω).phase, fun i => (X ω).occupation (i+j)) ∂P) =
      ∫⁻ ω, F j (X ω).encode ∂P := by
    have hj := joint_stationary hX hs (-j)
    simp only [sub_neg_eq_add] at hj
    rw [← lintegral_map (hF j) (hsh j), hj]
    exact lintegral_map (hF j) (Config.measurable_encode.comp hX)
  calc
    _ = ∑' j, ∫⁻ ω, F j ((X ω).phase, fun i => (X ω).occupation (i+j)) ∂P :=
      lintegral_tsum fun j => ((hF j).comp (hsh j)).aemeasurable
    _ = ∑' j, ∫⁻ ω, F j (X ω).encode ∂P := tsum_congr he
    _ = ∫⁻ ω, ∑' j, F j (X ω).encode ∂P :=
      (lintegral_tsum fun j => ((hF j).comp (Config.measurable_encode.comp hX)).aemeasurable).symm
    _ = ∫⁻ ω, a * g (X ω).occupation ∂P := by
      apply lintegral_congr
      intro ω
      unfold F Config.encode
      rw [ENNReal.tsum_mul_right, ha]
    _ = _ := lintegral_const_mul _ ((hg.comp Config.measurable_occupation).comp hX)

end Work2.Model

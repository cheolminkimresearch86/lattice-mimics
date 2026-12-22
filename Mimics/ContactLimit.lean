module

public import Mimics.ContactClasses

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Stability
set_option maxHeartbeats 800000

variable {a B : ℝ} {ha : 0 < a} {P : Measure Counts}

theorem fixed_uniform (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (he : threshold P ≤ a*B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 B, ∀ x ∈ fixedSet ha b, x < ε := by
  by_contra hh
  rw [not_eventually,frequently_iff_seq_forall] at hh
  obtain ⟨D,hd,hbad⟩ := hh
  have hu := stable_eventually ha hB hw hp he tendsto_const_nhds hd
    (show Tendsto (fun n : ℕ => n) atTop atTop from tendsto_id) (good_contact hp hε)
  obtain ⟨n,hn⟩ := hu.exists
  apply hbad n
  rintro _ ⟨Q,⟨hq,hm⟩,rfl⟩
  have ht : Trial ha (D n) n Q := ⟨hq,Or.inl ⟨0,fun r hr _ => hm.2 r hr⟩⟩
  have hh' := hn ha _ ht 0
  rw [shifted_contact] at hh'
  exact hh'

theorem contact_limits (ha : 0 < a) (hu : a < 1) (hp : Sampled a P) :
    Tendsto (fixedSup ha) (𝓝[<] (threshold P / a)) (𝓝 0) ∧
    Tendsto (stationarySup ha) (𝓝[<] (threshold P / a)) (𝓝 0) := by
  have hb : 0 < threshold P / a :=
    div_pos (by unfold threshold; linarith [Gaps.rho_lt ⟨ha,hu⟩ hp]) ha
  have he : a * (threshold P / a) = threshold P := mul_div_cancel₀ _ ha.ne'
  have hw : a*(1+threshold P/a) ≤ 1 := by linarith [Gaps.threshold_lt ⟨ha,hu⟩ hp]
  have ht := fun {ε : ℝ} (hε : 0 < ε) =>
    (fixed_uniform ha hb hw hp he.ge hε).filter_mono (nhdsWithin_le_nhds (s:=Set.Iio (threshold P/a)))
  constructor
  · apply sup_limit (S:=fixedSet ha)
    · rintro _ _ ⟨Q,_,rfl⟩
      exact contact_nonneg Q
    exact fun _ h => ht h
  · apply sup_limit (S:=stationarySet ha)
    · rintro _ _ ⟨Q,_,rfl⟩
      exact contact_nonneg Q
    intro ε hε
    filter_upwards [ht hε,(lt_mem_nhds hb : ∀ᶠ b in 𝓝 (threshold P / a), 0 < b).filter_mono
      nhdsWithin_le_nhds] with b h h' x hx
    exact h _ (stationary_sub ha h' hx)

theorem threshold_tolerance (ha : 0 < a) (hu : a < 1) (hp : Sampled a P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ Q : Measure Counts, Trial ha (threshold P / a) m Q →
      ∀ k, siteContact Q k < ε := by
  have hb : 0 < threshold P / a :=
    div_pos (by unfold threshold; linarith [Gaps.rho_lt ⟨ha,hu⟩ hp]) ha
  have he : a * (threshold P / a) = threshold P := mul_div_cancel₀ _ ha.ne'
  exact finite_tolerance ha hb (by linarith [Gaps.threshold_lt ⟨ha,hu⟩ hp]) hp he.ge hε

end Mimics.Stability

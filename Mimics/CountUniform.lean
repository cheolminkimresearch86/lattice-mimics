module

public import Mimics.CountIdentify
public import Mimics.CountVariation

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Stability
set_option maxHeartbeats 800000

variable {a B : ℝ} {P : Measure Counts}
variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
variable {A D : ι → ℝ} {m : ι → ℕ}

def Good (P : Measure Counts) (R : Measure Counts → Prop) : Prop :=
  ∀ (μ : ℕ → Law) (ν : Law), (ν : Measure Counts) = P → Tendsto μ atTop (𝓝 ν) →
    Bounds μ → ∀ᶠ n in atTop, R (μ n)

theorem stable_eventually (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (he : threshold P ≤ a*B)
    (hs : Tendsto A l (𝓝 a)) (hd : Tendsto D l (𝓝 B)) (hm : Tendsto m l atTop)
    {R : Measure Counts → Prop} (hg : Good P R) :
    ∀ᶠ i in l, ∀ (h : 0 < A i) (Q : Measure Counts), Trial h (D i) (m i) Q →
      ∀ k, R (Q.map (shift k)) := by
  by_contra hh
  rw [not_eventually,frequently_iff_seq_forall] at hh
  obtain ⟨φ,hφ,hbad⟩ := hh
  push Not at hbad
  choose h Q hq k hk using hbad
  have hprob (n : ℕ) : IsProbabilityMeasure ((Q n).map (shift (k n))) :=
    (Measure.isProbabilityMeasure_map_iff (translateIndices (k n)).measurable.aemeasurable).mpr
      (hq n).1
  let μ (n : ℕ) : Law := ⟨_,hprob n⟩
  have ht : TestSequence a B (A ∘ φ) (D ∘ φ) μ := by
    refine ⟨h,hs.comp hφ,hd.comp hφ,fun r hr => ?_⟩
    filter_upwards [(hd.comp hφ).eventually (lt_mem_nhds hB),
      (hm.comp hφ).eventually (eventually_ge_atTop (2*r))] with n hn hr'
    exact recenter hn (hq n) hr hr' (k n)
  obtain ⟨ν,ψ,hψ,hu⟩ := compact_counts (sequence_bounds hB ht)
  have ht' : TestSequence a B (A ∘ φ ∘ ψ) (D ∘ φ ∘ ψ) (μ ∘ ψ) :=
    ⟨fun n => ht.pos (ψ n),ht.spacing.comp hψ.tendsto_atTop,ht.band.comp hψ.tendsto_atTop,
      fun r hr => hψ.tendsto_atTop.eventually (ht.match_order r hr)⟩
  have hi := identify ha hB hw hp he ht' hu
  obtain ⟨n,hn⟩ := (hg _ _ hi hu (sequence_bounds hB ht')).exists
  exact hk (ψ n) hn

theorem good_tv (hp : Sampled a P) (J : Finset ℤ) {ε : ℝ} (hε : 0 < ε) :
    Good P (fun Q => TV J P Q ε) := by
  rintro μ ν rfl ht _
  exact block_tv ht hp J hε

theorem good_polynomial {I : Type} (P : Measure Counts) (u : I → ℤ) (p : MvPolynomial I ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    Good P (fun Q => Integrable (value u p) Q ∧
      |(∫ N, value u p N ∂Q) - (∫ N, value u p N ∂P)| < ε) := by
  rintro μ ν rfl ht hb
  have hh := regular_polynomial hb u p
  obtain ⟨C,_,hu⟩ := hh.2 1 zero_lt_one
  filter_upwards [hu,Metric.tendsto_nhds.mp (regular_limit ht hh) ε hε] with n hn hi
  rw [Real.dist_eq] at hi
  simp only [pow_one] at hn
  exact ⟨hn.1.mono' hh.1.aestronglyMeasurable (ae_of_all _ fun _ => (Real.norm_eq_abs _).le),hi⟩

theorem good_contact (hp : Sampled a P) {ε : ℝ} (hε : 0 < ε) :
    Good P (fun Q => contact Q < ε) := by
  rintro μ ν rfl ht hb
  exact (contact_limit ht hp hb).eventually (gt_mem_nhds hε)

theorem contact_nonneg (Q : Measure Counts) : 0 ≤ contact Q :=
  integral_nonneg (fun _ => Nat.cast_nonneg _)

end Mimics.Stability

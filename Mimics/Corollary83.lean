module

public import Mimics.CountUniform

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Stability
set_option maxHeartbeats 800000

variable {a B : ℝ} {P : Measure Counts} {A D : ℕ → ℝ} {m : ℕ → ℕ} {Q : ℕ → Measure Counts}

def siteContact (Q : Measure Counts) (k : ℤ) := ∫ N, ((N k).descFactorial 2 : ℝ) ∂Q

theorem shifted_contact (Q : Measure Counts) (k : ℤ) : contact (Q.map (shift k)) = siteContact Q k := by
  have he : MeasurableEmbedding (shift k) := (translateIndices k).measurableEmbedding
  rw [contact,he.integral_map,siteContact]
  simp only [shift,zero_add]

theorem sup_limit {ι : Type} {l : Filter ι} {S : ι → Set ℝ}
    (hn : ∀ i, ∀ x ∈ S i, 0 ≤ x)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x ∈ S i, x < ε) :
    Tendsto (fun i => sSup (S i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hu _ (half_pos he)] with i hi
  rw [Real.dist_eq,sub_zero]
  rcases (S i).eq_empty_or_nonempty with hx|⟨x,hx⟩
  · simpa [hx]
  have hh (y) (hy : y ∈ S i) := (hi y hy).le
  rw [abs_of_nonneg ((hn i x hx).trans (le_csSup ⟨_,hh⟩ hx))]
  exact (csSup_le ⟨x,hx⟩ hh).trans_lt (half_lt_self he)

def Stable (P : Measure Counts) (Q : ℕ → Measure Counts) : Prop :=
  (∀ J : Finset ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℤ,
    TV J P ((Q n).map (shift k)) ε) ∧
  (∀ J : Finset ℤ, ∀ p : MvPolynomial J ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℤ,
    Integrable (value (fun j : J => k+j.val) p) (Q n) ∧
    |(∫ N, value (fun j : J => k+j.val) p N ∂Q n) -
      (∫ N, value (fun j : J => j.val) p N ∂P)| < ε) ∧
  Tendsto (fun n => sSup (Set.range (siteContact (Q n)))) atTop (𝓝 0)

theorem shifted_eval (J : Finset ℤ) (p : MvPolynomial J ℝ) (k : ℤ) :
    (value (fun j : J => j.val) p) ∘ shift k = value (fun j : J => k+j.val) p := by
  funext N
  simp only [Function.comp_apply,value,shift,add_comm _ k]

theorem corollary_8_3 (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (he : threshold P ≤ a*B)
    (hs : Tendsto A atTop (𝓝 a)) (hd : Tendsto D atTop (𝓝 B)) (hm : Tendsto m atTop atTop)
    (hA : ∀ n, 0 < A n) (hq : ∀ n, Trial (hA n) (D n) (m n) (Q n)) :
    Stable P Q := by
  have h := fun {R} (hg : Good P R) => stable_eventually ha hB hw hp he hs hd hm hg
  refine ⟨fun J ε hε => ?_,fun J p ε hε => ?_,?_⟩
  · exact (h (good_tv hp J hε)).mono fun n hn => hn _ _ (hq n)
  · filter_upwards [h (good_polynomial P (fun j : J => j.val) p hε)] with n hn k
    have he' : MeasurableEmbedding (shift k) := (translateIndices k).measurableEmbedding
    obtain ⟨hi,hu⟩ := hn _ _ (hq n) k
    rw [←shifted_eval]
    refine ⟨he'.integrable_map_iff.mp hi,?_⟩
    rw [he'.integral_map] at hu
    exact hu
  · apply sup_limit
    · rintro n _ ⟨k,rfl⟩
      rw [←shifted_contact]
      exact contact_nonneg _
    intro ε hε
    filter_upwards [h (good_contact hp hε)] with n hn
    rintro _ ⟨k,rfl⟩
    rw [←shifted_contact]
    exact hn _ _ (hq n) k

theorem finite_tolerance (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (he : threshold P ≤ a*B) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ Q : Measure Counts, Trial ha B m Q → ∀ k, siteContact Q k < ε := by
  have h := stable_eventually ha hB hw hp he tendsto_const_nhds tendsto_const_nhds
    (show Tendsto (fun n : ℕ => n) atTop atTop from tendsto_id) (good_contact hp hε)
  obtain ⟨m,hm,hh⟩ := ((eventually_gt_atTop 0).and h).exists
  exact ⟨m,hm,fun Q hq k => by rw [←shifted_contact]; exact hh ha _ hq k⟩

end Mimics.Stability

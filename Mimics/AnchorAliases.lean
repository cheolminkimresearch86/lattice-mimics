module

public import Mimics.AnchorOverlap

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open Sampling
variable {r : ℕ} {a B : ℝ} {P : Measure Counts}

def region (r : ℕ) (a : ℝ) := {η : Coordinates r |
  ∃ ξ ∈ band r a, ∃ d ∈ sparse r, η = ξ + d}

theorem carrier_probability (hr : 0 < r) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : Sampled a P) {S : Finset ℤ} (hs : S.card ≤ 3) :
    carried (region r a) (fun z => P.real (active z ∩ Binary.occupied S)) := by
  let _ : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  simp_rw [overlap_identity hp]
  apply carrier_sum
  intro T ht
  have hc := (card_le_card (mem_powerset.mp ht)).trans hs
  have hd : (S \ T).card ≤ 3 := (card_le_card sdiff_subset).trans hs
  exact carrier_mul (carrier_minor ha hc) (carrier_hits hd)
    (fun ξ hξ d he => ⟨ξ,hξ,d,he,rfl⟩)

theorem alias_bound (hw : a*(1+B) ≤ 1) {η : Coordinates r} (hη : η ∈ region r a)
    (k : Sites r) (hm : ∀ i, |(η+vec k) i| < a*B) :
    |∑ i, (η+vec k) i| ≤ 12 := by
  obtain ⟨ξ,⟨hb,hb'⟩,d,⟨E,hE,he,hd⟩,rfl⟩ := hη
  have hk (i) : |vec k i| < 1 + |d i| := by
    have h := hm i
    simp only [Pi.add_apply] at h
    have h1 := abs_sub ((ξ i+d i)+vec k i) (ξ i+d i)
    rw [add_sub_cancel_left] at h1
    linarith [hb i,abs_add_le (ξ i) (d i)]
  have he' (i) (hi : i ∉ E) : vec k i = 0 := by
    have h := hk i
    rw [he i hi,abs_zero,add_zero] at h
    have hh : |k i| < 1 := by exact_mod_cast (show |(k i:ℝ)| < 1 from h)
    show (k i:ℝ) = 0
    exact_mod_cast (by rw [abs_lt] at hh;omega : k i = 0)
  have hsum : |∑ i, vec k i| ≤ (3:ℝ)*(5/2) := by
    rw [←sum_subset (subset_univ E) (fun i _ hi => he' i hi)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (5/2:ℝ)) ?_).trans ?_)
    · intro i _
      have hdi : |d i| ≤ 3/2 :=
        (single_le_sum (f:=fun j => |d j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans hd
      linarith [hk i]
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hE) (by norm_num)
  simp only [Pi.add_apply,sum_add_distrib]
  refine (abs_add_le _ _).trans ?_
  have h1 := (abs_sum_le_sum_abs d univ).trans hd
  linarith [abs_add_le (∑ i, ξ i) (∑ i, d i)]

end Mimics.Coupling

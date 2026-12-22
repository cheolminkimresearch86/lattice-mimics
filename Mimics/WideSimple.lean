module

public import Mimics.DiagonalGrid

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Wide
set_option maxHeartbeats 800000

variable {a b B : ℝ} {ha : 0 < a} {J : Measure Joint}

theorem reference_zero (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (g : Envelope b a) (k : ℤ) (hf : Box B (probe g k)) :
    (∫ x, probe g k x * (sineDensity x:ℂ)) = 0 := by
  obtain ⟨P,hp,hm⟩ := admissible_fixed ha hB hw
  rw [← ((hm 0).2 2 (by decide) _ hf).2.2,fixed,(embedding_grid ha 0).integral_map]
  exact integral_eq_zero_of_ae (hp.2.1.mono fun N hn => probe_zero g k hn)

theorem single_site (hB : 0 < B) (hj : JointLaw J) (hm : Mimic B (physical ha J))
    (g : Envelope b a) (k : ℤ) (hf : Box B (probe g k)) :
    ∀ᵐ p ∂J, p.2 k ≤ 1 := by
  obtain ⟨hs,hi,he⟩ := hm.2 2 (by decide) _ hf
  have hw := Hole.moving_gap hB ha hj hm
  have hz := he.trans (reference_zero ha hB hw g k hf)
  have hg := (grid_measurable ha).aemeasurable (μ:=J)
  have hsum := ae_of_ae_map hg hs
  let f (p : Joint) := (grid ha p.1 p.2).factorialSum (probe g k)
  have hint : Integrable f J := (integrable_map_measure hi.1 hg).mp hi
  have hzero : (∫ p, f p ∂J) = 0 := (integral_map hg hi.1).symm.trans hz
  have hnn : 0 ≤ᵐ[J] (fun p => (f p).re) := by
    filter_upwards [hsum] with p hp
    change 0 ≤ (f p).re
    unfold f
    rw [Config.factorialSum,Complex.re_tsum hp]
    exact tsum_nonneg fun l => probe_nn g k l
  have hall := (integral_eq_zero_iff_of_nonneg_ae hnn hint.re).mp
    ((integral_re hint).trans (by rw [hzero,map_zero]))
  filter_upwards [hsum,hj.2,hall] with p hp ht h0
  exact detect g k ht hp h0

theorem simple_above_nyquist (ha : 0 < a) (hj : JointLaw J)
    (hm : Mimic B (physical ha J)) (hb : 1/2 < a*B) :
    ∀ᵐ p ∂J, ∀ k : ℤ, p.2 k ≤ 1 := by
  have h : a⁻¹ / 2 < B := by
    rw [show a⁻¹/2 = 1/2/a by ring,div_lt_iff₀ ha,mul_comm B]
    exact hb
  obtain ⟨_,g,_⟩ := envelope_exists (half_pos (sub_pos.mpr h)) a
  refine ae_all_iff.mpr fun k => single_site (lt_trans (by positivity) h)
    hj hm g k ?_
  exact diagonal_box (by positivity) (by linarith) (g.test_box (a*k) 1)

theorem simple_config (ha : 0 < a) (hj : JointLaw J)
    (hm : Mimic B (physical ha J)) (hb : 1/2 < a*B) :
    ∀ᵐ p ∂J, (grid ha p.1 p.2).Simple :=
  (simple_above_nyquist ha hj hm hb).mono fun p h => (grid_simple_iff ha p.1 p.2).mpr h

end Mimics.Wide

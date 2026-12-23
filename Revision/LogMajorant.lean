module
public import Revision.Seam
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Mimics.Endpoint.Seam
set_option maxHeartbeats 1400000
variable {x y z : ℝ} {N M : ℕ} {Z : ℝ → ℝ}

def inverseSide (M : ℕ) := (Ioc 1 (M:ℝ)).indicator (fun t : ℝ => 1/t)
def middle (M : ℕ) (z : ℝ) := inverseSide M z + inverseSide M (-z)

theorem middle_area (hm : (16:ℝ) ≤ M) :
    Integrable (middle M) ∧ (∫ z, middle M z) = 2*log M := by
  have hc : ContinuousOn (fun t : ℝ => 1/t) (Icc 1 (M:ℝ)) :=
    continuousOn_const.div continuousOn_id fun t ht => (zero_lt_one.trans_le ht.1).ne'
  have hi : Integrable (inverseSide M) :=
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have he : (∫ z, inverseSide M z) = log M := by
    rw [inverseSide,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le
      (by linarith : (1:ℝ) ≤ M),integral_one_div_of_pos one_pos (by linarith),div_one]
  refine ⟨hi.add hi.comp_neg,?_⟩
  unfold middle
  rw [integral_add hi hi.comp_neg,integral_neg_eq_self,he];ring

theorem middle_nn (M : ℕ) (z : ℝ) : 0 ≤ middle M z := by
  have hh (t : ℝ) : 0 ≤ inverseSide M t := by
    by_cases ht : t ∈ Ioc 1 (M:ℝ)
    · rw [inverseSide,indicator_of_mem ht];exact one_div_nonneg.mpr (zero_le_one.trans ht.1.le)
    · rw [inverseSide,indicator_of_notMem ht]
  exact add_nonneg (hh _) (hh _)

theorem middle_at (hz : 1 < |z|) (hu : |z| ≤ M) : middle M z = 1/|z| := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h] at hz hu ⊢
    rw [middle,inverseSide,indicator_of_mem (show z ∈ Ioc 1 (M:ℝ) from ⟨hz,hu⟩),
      indicator_of_notMem (show -z ∉ Ioc 1 (M:ℝ) by intro ht;linarith [ht.1]),add_zero]
  · rw [abs_of_nonpos h] at hz hu ⊢
    rw [middle,inverseSide,indicator_of_mem (show -z ∈ Ioc 1 (M:ℝ) from ⟨hz,hu⟩),
      indicator_of_notMem (show z ∉ Ioc 1 (M:ℝ) by intro ht;linarith [ht.1]),zero_add]

theorem peak_area (M : ℕ) (x : ℝ) : Integrable (peaks M x) ∧ (∫ z, peaks M x z) = 6 := by
  obtain ⟨hi,he⟩ := spike_area one_pos
  have ht := (hi.comp_sub_left x).add (hi.comp_sub_left (x+M))
  refine ⟨ht.add (hi.comp_sub_left (x-M)),?_⟩
  unfold peaks
  rw [integral_add (f:=fun z => spike 1 (x-z)+spike 1 (x+M-z)) ht (hi.comp_sub_left _),integral_add (hi.comp_sub_left _) (hi.comp_sub_left _),
    integral_sub_left_eq_self,integral_sub_left_eq_self,integral_sub_left_eq_self,he]
  norm_num

def cut (M : ℕ) := √(√(M:ℝ)/4)
theorem cut_sq (M : ℕ) : cut M ^2 = √(M:ℝ)/4 := sq_sqrt (by positivity)
theorem cut_four (M : ℕ) : cut M ^4 = M/16 := by
  rw [show 4=2*2 by rfl,pow_mul,cut_sq,div_pow,sq_sqrt (by positivity)];ring

def majorant (N M : ℕ) (Z : ℝ → ℝ) (x z : ℝ) :=
  |Z z| * (96*N/M) + middle M z * (2304*(N:ℝ)^2/M) +
  tails (cut M) z * (4608*(N:ℝ)^2*log M/√(M:ℝ)) + peaks M x z * (73728*(N:ℝ)^2/M^2)

theorem majorant_area (hm : (16:ℝ) ≤ M) (hi : Integrable Z) (ht : (∫ z, |Z z|) ≤ 24*N)
    (x : ℝ) : Integrable (majorant N M Z x) ∧
    (∫ z, majorant N M Z x z) ≤ 600000*(N:ℝ)^2*(1+log M)/M := by
  have hp : (0:ℝ) < M := by linarith
  obtain ⟨ha,ha'⟩ := middle_area hm
  obtain ⟨hb,hb'⟩ := tails_area (show 0 < cut M by unfold cut;positivity)
  obtain ⟨hc,hc'⟩ := peak_area M x
  have hi1 := hi.abs.mul_const (96*(N:ℝ)/M)
  have hi2 := ha.mul_const (2304*(N:ℝ)^2/M)
  have hi3 := hb.mul_const (4608*(N:ℝ)^2*log M/√(M:ℝ))
  have hi4 := hc.mul_const (73728*(N:ℝ)^2/M^2)
  refine ⟨((hi1.add hi2).add hi3).add hi4,?_⟩
  unfold majorant
  rw [integral_add (f:=fun z => |Z z| * (96*N/M) + middle M z * (2304*(N:ℝ)^2/M) + tails (cut M) z * (4608*(N:ℝ)^2*log M/√(M:ℝ))) ((hi1.add hi2).add hi3) hi4,
    integral_add (f:=fun z => |Z z| * (96*N/M) + middle M z * (2304*(N:ℝ)^2/M)) (hi1.add hi2) hi3,
    integral_add hi1 hi2,integral_mul_const,integral_mul_const,integral_mul_const,
    integral_mul_const,ha',hb',hc',cut_sq]
  have he : 4/(√(M:ℝ)/4)*(4608*(N:ℝ)^2*log M/√(M:ℝ)) = 73728*(N:ℝ)^2*log M/M := by
    field_simp
    rw [sq_sqrt hp.le];ring
  rw [he]
  have hs : 73728*(N:ℝ)^2/M^2 ≤ 73728*(N:ℝ)^2/M := by
    apply div_le_div_of_nonneg_left (by positivity) hp; nlinarith
  refine le_trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right ht (by positivity)) le_rfl) le_rfl)
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤6))) ?_
  field_simp
  linarith [sq_nonneg (N:ℝ),mul_le_mul_of_nonneg_right (large_log hm) (sq_nonneg (N:ℝ))]

end Mimics.Endpoint.Seam

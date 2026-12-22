module

public import Mimics.ShellTail
public import Mimics.ExteriorMean

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {I D E S W V : Finset ℤ} {A : Finset (Finset ℤ)}
variable {U g χ F : ℤ → ℝ} {u : Finset ℤ → ℤ → ℝ}

variable {a θ B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}

structure WindowTest (a θ B x : ℝ) (W S : Finset ℤ) (F : ℤ → ℝ) : Prop where
  band : BandSeq a θ B F
  sub : S ⊆ W
  nn : ∀ i, 0 ≤ F i
  pos : ∀ i ∈ S, 0 < F i
  vanish : ∀ i ∈ W, i ∉ S → F i = 0
  tail : ∀ e ∉ W, ∀ i ∈ S, F e ≤ envelope x e * F i

def compensate (χ F : ℤ → ℝ) (i : ℤ) := F i / χ i

theorem cancel_mask (hc : ProbCut χ) (F : ℤ → ℝ) :
    (fun i => χ i * compensate χ F i) = F :=
  funext fun i => mul_div_cancel₀ _ (hc.pos i).ne'

theorem WindowTest.sep {x : ℝ} (h : WindowTest a θ B x W S F)
    (hc : ProbCut χ) (hx : 1 ≤ x) (hw : ∀ i ∈ W, |(i:ℝ)| ≤ 2*x) :
    Separator W (fun i => exterior x i / χ i) S (compensate χ F) := by
  refine ⟨h.sub,fun i => div_nonneg (h.nn i) (hc.pos _).le,
    fun i hi => div_pos (h.pos i hi) (hc.pos _),fun i hi hn => by
      simp [compensate,h.vanish i hi hn],?_⟩
  intro e he j hj i hi
  have h1 : ((j:ℝ)-e)^2 ≤ (1 + |(e:ℝ)| + 2*x)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hw j hj])) _
  have h2 : F i ≤ compensate χ F i := le_div_self (h.nn _) (hc.pos _) (hc.cap _)
  rw [compensate,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (hc.pos e)]
  calc
    _ ≤ (envelope x e * F i) * (1+|(e:ℝ)|+2*x)^2 :=
      mul_le_mul (h.tail e he i hi) h1 (sq_nonneg _) (mul_nonneg (env_nn hx _) (h.nn _))
    _ = exterior x e * F i := by unfold exterior;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (ext_nn hx _)

theorem error_small {x m : ℝ} (hx : 2 ≤ x) (hm : 0 ≤ m) (hu : m ≤ 5*x) :
    m * (∑' i, exterior x i) ≤ 1/2 ∧
    4*m^2*(∑' i, exterior x i) ≤ 2700/x^17 := by
  have hp : 0 < x := by linarith
  have he : 1 ≤ x := by linarith
  have hn : 0 ≤ ∑' i, exterior x i := tsum_nonneg (ext_nn he)
  have hb := (q_bound he).2
  constructor
  · apply (mul_le_mul hu hb hn (by positivity)).trans
    have ht : (2:ℝ)^18 ≤ x^18 := pow_le_pow_left₀ (by norm_num) hx _
    field_simp
    linarith
  · apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hu 2)
      (by norm_num : (0:ℝ) ≤ 4)) hb hn (by positivity)).trans
    field_simp
    norm_num

theorem compare_one [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {x : ℝ} (hx : 1 ≤ x) (hw : ∀ i ∈ W, |(i:ℝ)| ≤ 2*x)
    (hB : 0 < B) (hp : Mimic B (fixed ha θ P)) (hq : Mimic B (fixed ha θ Q))
    (hμ : Fair μ) (hc : ProbCut χ) (hb : BandSeq a θ B χ)
    (ht : WindowTest a θ B x W S F) :
    Integrable (loss S (compensate χ F)) (retained P μ χ) ∧
    (retained P μ χ).real {S.val} - errorMass (retained P μ χ) S (compensate χ F) ≤
      (retained Q μ χ).real {S.val} := by
  have hs := ht.sep hc hx hw
  exact score_transfer hB hp hq hμ hc hb hs.nn ((cancel_mask hc F).symm ▸ ht.band :
    BandSeq a θ B (fun i => χ i * compensate χ F i)) hs.pos

theorem lemma_6_4 [IsProbabilityMeasure P] {x : ℝ}
    (hx : 2 ≤ x) (hw : ∀ i ∈ W, |(i:ℝ)| ≤ 2*x) (hm : W.card ≤ 5*x)
    (hB : 0 < B) (hp : Mimic B (fixed ha θ P)) (hs : ∀ᵐ N ∂P, ∀ j, N j ≤ 1)
    (hμ : Fair μ) (hc : ProbCut χ) (hb : BandSeq a θ B χ)
    (ht : ∀ S ∈ A, WindowTest a θ B x W S (u S)) :
    ∑ S ∈ A, errorMass (retained P μ χ) S (compensate χ (u S)) ≤ 2700 / x^17 := by
  have hx' : 1 ≤ x := by linarith
  obtain ⟨h1,h2⟩ := error_small hx (Nat.cast_nonneg W.card) hm
  exact (reference_error hs (means hB hp) hμ hc
    (fun S h => (ht S h).sep hc hx' hw)
    (fun S h => (compare_one hx' hw hB hp hp hμ hc hb (ht S h)).1)
    (ext_nn hx') (q_bound hx').1 h1).trans h2

end Mimics.Pattern

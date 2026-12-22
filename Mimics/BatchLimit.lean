module

public import Mimics.BatchFactorial

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {T : Finset Slot} {χ : ℤ → ℝ}

open Work2.Model.Config
variable {N : Counts} {r : ℕ} {F U : ℤ → ℝ} {θ : ℝ}

open Work2.W8
open scoped FourierTransform

def BandSeq (a θ B : ℝ) (F : ℤ → ℝ) : Prop :=
  ∃ f : SchwartzMap ℝ ℂ, (∀ j, f (site a θ j) = (F j:ℂ)) ∧
    ∃ d < B, tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Set.Icc (-d) d

def massTerm (P : Measure Counts) (F : ℤ → ℝ) (T : Finset Slot) :=
  P.real (live T) * weight F T

def profile (P : Measure Counts) (F : ℤ → ℝ) (r : ℕ) :=
  ∑' A : Batch r, massTerm P F A.val

def partition (F : ℤ → ℝ) (r : ℕ) (N : Counts) :=
  ∑' A : Batch r, entry F A.val N

def matched (P : Measure Counts) (F : ℤ → ℝ) (r : ℕ) :=
  ∀ᵐ N ∂P, Summable (fun A : Batch r => entry F A.val N)

def perOrder (P : Measure Counts) (F : ℤ → ℝ) (r : ℕ) :=
  ∫ N, partition F r N ∂P

theorem zero_batch (A : Batch 0) : A.val = ∅ := card_eq_zero.mp A.property

theorem order_zero [IsProbabilityMeasure P] (F : ℤ → ℝ) :
    matched P F 0 ∧ Integrable (partition F 0) P ∧ perOrder P F 0 = 1 := by
  let t : Batch 0 := ⟨∅,rfl⟩
  have hu (A : Batch 0) (h : A ≠ t) : False := h (Subtype.ext (zero_batch A))
  have he (N : Counts) : partition F 0 N = 1 := by
    rw [partition,tsum_eq_single t (fun A h => (hu A h).elim)]
    simp [t,entry,live,weight]
  refine ⟨ae_of_all _ fun N => summable_of_ne_finset_zero (s:={t}) ?_,?_,?_⟩
  · exact fun A h => (hu A (by simpa using h)).elim
  · simp only [show partition F 0 = fun _ => 1 from funext he,integrable_const]
  · simp [perOrder,he]

theorem match_series (hp : Mimic B (fixed ha θ P)) [IsProbabilityMeasure P]
    {f : SchwartzMap ℝ ℂ} (he : ∀ j, f (site a θ j) = (F j:ℂ))
    {d : ℝ} (hd : d < B) (hb : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Set.Icc (-d) d) (n : ℕ) :
    matched P F (n+1) ∧ Integrable (partition F (n+1)) P ∧
      perOrder P F (n+1) =
        (∫ x, cellTensor f n x * (sineDensity x : ℂ)).re / (n+1).factorial := by
  obtain ⟨hs,hi,hi'⟩ := hp.2 _ (Nat.succ_pos n) _ (tensor_box f hb n hd)
  let G := fun C : Config => C.factorialSum (cellTensor f n)
  have h := ((embedding_grid ha θ).ae_map_iff.mp hs).mono fun N hN => batch_tensor f he hN
  have hg : Integrable (G ∘ grid ha θ) P := (embedding_grid ha θ).integrable_map_iff.mp hi
  have hx : partition F (n+1) =ᵐ[P] (fun N => (G (grid ha θ N)).re / (n+1).factorial) :=
    h.mono fun _ hN => hN.tsum_eq
  refine ⟨h.mono fun _ hN => hN.summable,(hg.re.div_const _).congr hx.symm,?_⟩
  rw [perOrder,integral_congr_ae hx,integral_div,←hi',fixed,(embedding_grid ha θ).integral_map]
  exact congrArg (fun t : ℝ => t / (n+1).factorial) (integral_re hg)

theorem match_bound [IsProbabilityMeasure P] (hp : Mimic B (fixed ha θ P))
    (hf : BandSeq a θ B F) :
    ∃ K : ℝ, ∀ r, matched P F r ∧ Integrable (partition F r) P ∧
      perOrder P F r ≤ K^r / r.factorial := by
  obtain ⟨f,he,d,hd,hb⟩ := hf
  refine ⟨∫ x, ‖f x‖,fun r => ?_⟩
  cases r with
  | zero =>
    obtain ⟨hm,hi,h⟩ := order_zero (P:=P) F
    exact ⟨hm,hi,by simp [h]⟩
  | succ n =>
    obtain ⟨hm,hi,h⟩ := match_series hp he hd hb n
    refine ⟨hm,hi,?_⟩
    rw [h]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (Complex.re_le_norm _).trans
    apply (reference_bound _).trans
    simp_rw [cellTensor_apply,norm_prod]
    rw [integral_fintype_prod_volume_eq_prod (ι:=Fin (n+1)) (E:=fun _ => ℝ)
      (fun _ x => ‖f x‖)]
    simp

end Mimics.Pattern

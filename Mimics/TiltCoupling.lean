module

public import Mimics.CutLaw
public import Mimics.FieldTilt

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
theorem coin_law {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) : Law (coin p) :=
  ⟨by rintro (_|_) <;> simp [coin,hp.1,hp.2],by simp [coin]⟩

/-- The three cells of one shared uniform, cut at p and post p s. -/
def cells (p s : ℝ) (b : Bool × Bool) :=
  if b.1 then (if b.2 then p else 0) else (if b.2 then delta p s else 1-post p s)

def bit (b : Bool) : ℝ := if b then 1 else 0
def flipUp (b : Bool × Bool) : Bool := !b.1 && b.2
theorem cells_law {p s : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : 0 ≤ s) :
    Law (cells p s) := by
  constructor
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> simp [cells,hp.1,(post_mem hp s).2,(delta_bounds hp hs).1]
  · simp [Fintype.sum_prod_type,cells,delta]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p s t : ι → ℝ}
def trials (p : ι → ℝ) := tensor (fun i => coin (p i))
def coupled (p s : ι → ℝ) := tensor (fun i => cells (p i) (s i))
def likelihood (p s : ι → ℝ) (x : ι → Bool) := ∏ i, LR (p i) (s i) (x i)
def Prob (p : ι → ℝ) := ∀ i, p i ∈ Set.Icc (0:ℝ) 1
theorem trials_law (hp : Prob p) : Law (trials p) := tensor_law fun i => coin_law (hp i)
theorem coupled_law (hp : Prob p) (hs : ∀ i, 0 ≤ s i) :
    Law (coupled p s) := tensor_law fun i => cells_law (hp i) (hs i)

theorem original (p s : ι → ℝ) (F : (ι → Bool) → ℝ) :
    E (coupled p s) (fun x => F (Prod.fst ∘ x)) = E (trials p) F := by
  apply tensor_map
  rintro i (_|_) <;> simp [sum_filter,Fintype.sum_prod_type,cells,coin,delta]

theorem shifted (p s : ι → ℝ) (F : (ι → Bool) → ℝ) :
    E (coupled p s) (fun x => F (Prod.snd ∘ x)) =
      E (trials (fun i => post (p i) (s i))) F := by
  apply tensor_map
  rintro i (_|_) <;> simp [sum_filter,Fintype.sum_prod_type,cells,coin,delta]

theorem flips (p s : ι → ℝ) (F : (ι → Bool) → ℝ) :
    E (coupled p s) (fun x => F (flipUp ∘ x)) =
      E (trials (fun i => delta (p i) (s i))) F := by
  apply tensor_map
  rintro i (_|_) <;> simp [sum_filter,Fintype.sum_prod_type,cells,coin,flipUp,delta]
  ring

theorem cell_live {x : ι → Bool × Bool} (h : coupled p s x ≠ 0) (i : ι) :
    bit (x i).2 = bit (x i).1 + bit (flipUp (x i)) ∧
    (s i = 0 → (x i).1 = (x i).2) := by
  have hv := (prod_ne_zero_iff.mp h) i (mem_univ _)
  cases he : x i with
  | mk a b =>
    cases a <;> cases b <;> simp [he,cells,bit,flipUp,delta] at hv ⊢
    intro hs
    simp [hs,post,Z] at hv

theorem change (hp : Prob p) (s : ι → ℝ) (F : (ι → Bool) → ℝ) :
    E (coupled p s) (fun x => F (Prod.snd ∘ x)) =
      E (trials p) (fun x => likelihood p s x * F x) := by
  rw [shifted,E,E]
  refine sum_congr rfl fun x _ => ?_
  dsimp only [trials,tensor,likelihood]
  rw [← mul_assoc,← prod_mul_distrib]
  simp_rw [LR_coin (hp _)]

theorem LR_mean (hp : Prob p) (s : ι → ℝ) :
    E (trials p) (likelihood p s) = 1 := by
  have he := change hp s (fun _ => 1)
  rw [shifted p s (fun _ => 1),constE (trials_law (fun i => post_mem (hp i) (s i)))] at he
  simpa only [mul_one] using he.symm

theorem LR_cross (hp : Prob p) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) :
    E (trials p) (fun x => likelihood p s x * likelihood p t x) ≤
      exp (∑ i, s i*t i/4) := by
  unfold trials likelihood
  simp only [← prod_mul_distrib]
  rw [tensor_E _ (fun i b => LR (p i) (s i) b * LR (p i) (t i) b),exp_sum]
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => cross_coin (hp i) (hs i) (ht i)
  exact sum_nonneg fun b _ => mul_nonneg ((coin_law (hp i)).nn b) (by
    have hv := Zpos (hp i) (s i)
    have := Zpos (hp i) (t i)
    dsimp only [LR]
    split <;> positivity)

end Mimics.Cuts

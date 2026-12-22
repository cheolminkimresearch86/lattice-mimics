module

public import Mimics.OneExposure

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Edges (ι : Type) := ι × ι
abbrev Bonds (ι : Type) := Edges ι → Bool
def active (x : ι → Bool) (e : Edges ι) := x e.1 && x e.2
def incident (y : Bonds ι) (i : ι) : Prop := ∃ e, y e = true ∧ (e.1=i ∨ e.2=i)
def fac (a : ℝ) (b : Bool) : ℝ := if b then a else 1
def mobile (a : ι → ℝ) (y : Bonds ι) (i : ι) :=
  if incident y i then (1:ℝ) else a i / (1+a i)
def scale (a : ι → ℝ) (y : Bonds ι) :=
  ∏ i, if incident y i then a i else 1+a i
def bonds (J : Edges ι → ℝ) (x : ι → Bool) (e : Edges ι) :=
  if active x e then J e/(1+J e) else 0
def gibbs (a : ι → ℝ) (J : Edges ι → ℝ) (x : ι → Bool) :=
  (∏ i, fac (a i) (x i)) * ∏ e, fac (1+J e) (active x e)
def jointCost (a : ι → ℝ) (J : Edges ι → ℝ) (y : Bonds ι) :=
  scale a y * ∏ e, fac (J e) (y e)

variable {a : ι → ℝ} {J : Edges ι → ℝ}
theorem frac_prob {u : ℝ} (h : 0 ≤ u) : u/(1+u) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
omit [Fintype ι] [DecidableEq ι] in
theorem mob_prob (ha : ∀ i, 0 ≤ a i) (y : Bonds ι) : Prob (mobile a y) := by
  intro i; unfold mobile; split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact frac_prob (ha _)
omit [Fintype ι] [DecidableEq ι] in
theorem bonds_prob (hJ : ∀ e, 0 ≤ J e) (x : ι → Bool) : Prob (bonds J x) := by
  intro e; unfold bonds; split
  · exact frac_prob (hJ _)
  · exact ⟨le_rfl,zero_le_one⟩
omit [DecidableEq ι] in
theorem jointCost_nn (ha : ∀ i, 0 ≤ a i) (hJ : ∀ e, 0 ≤ J e) (y : Bonds ι) :
    0 ≤ jointCost a J y := by
  unfold jointCost scale
  exact mul_nonneg (prod_nonneg fun i _ => by have := ha i; split <;> positivity)
    (prod_nonneg fun e _ => by unfold fac; split; exact hJ _; exact zero_le_one)

theorem bond_factor (ha : ∀ i, 0 ≤ a i) (hJ : ∀ e, 0 ≤ J e) (x : ι → Bool) (y : Bonds ι) :
    gibbs a J x * trials (bonds J x) y =
      jointCost a J y * trials (mobile a y) x := by
  have h1 (e : Edges ι) :
      fac (1+J e) (active x e) * coin (bonds J x e) (y e) =
      if y e = true → active x e = true then fac (J e) (y e) else 0 := by
    have := hJ e
    cases he : active x e <;> cases hy : y e <;> simp [fac,bonds,he,coin] <;> field_simp; ring
  have h2 (i : ι) :
      (if incident y i then a i else 1+a i) * coin (mobile a y i) (x i) =
      if incident y i → x i = true then fac (a i) (x i) else 0 := by
    have := ha i
    by_cases hi : incident y i <;> cases hx : x i <;> simp [fac,mobile,hi,coin] <;> field_simp; ring
  have he : (∀ e, y e = true → active x e = true) ↔ ∀ i, incident y i → x i = true := by
    simp only [active,Bool.and_eq_true,incident]
    constructor
    · rintro h i ⟨e,hy,hx|hx⟩ <;> subst i
      · exact (h e hy).1
      · exact (h e hy).2
    · exact fun h e hy => ⟨h _ ⟨e,hy,Or.inl rfl⟩,h _ ⟨e,hy,Or.inr rfl⟩⟩
  unfold gibbs jointCost trials tensor scale
  rw [mul_assoc,mul_right_comm (∏ i, if incident y i then a i else 1+a i),
    ← prod_mul_distrib,← prod_mul_distrib]
  simp only [h1,h2,Fintype.prod_ite_zero,he]
  split <;> simp

end Mimics.Cuts

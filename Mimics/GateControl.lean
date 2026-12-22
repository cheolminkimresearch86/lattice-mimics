module

public import Mimics.GateProducts

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t s n D : ℕ} {γ : ℝ}


open Labels
variable {a C A β : ℝ}

theorem derivative_scale (ha : 0 < a) (hL : 0 < L) (hl : a/2 ≤ (L:ℝ)/M)
    {j y : Fin M} (hne : j ≠ y) :
    (2*π/L)^2 ≤ (π/a)^2 * ‖node j - node y‖^2 := by
  have hm : (0:ℝ) < M := by exact_mod_cast (Nat.zero_le _).trans_lt j.isLt
  have hg : (1:ℝ) ≤ sep j y := by exact_mod_cast sep_pos hne
  have hh : 4/(M:ℝ) ≤ ‖node j - node y‖ := by
    rw [chord]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (chord_floor j y) two_pos.le)
    field_simp
    linarith
  have hb : 2*π/L ≤ π/a*(4/M) := by
    rw [le_div_iff₀ hm] at hl
    field_simp
    linarith
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hb.trans (mul_le_mul_of_nonneg_left hh (by positivity))) _

theorem site_ratio (ha : 0 < a) (hL : 0 < L) (hl : a/2 ≤ (L:ℝ)/M)
    {x : Fin t → Fin M} (hx : Function.Injective x) {j y : Fin M}
    (hy : y ∈ sitesOf x) (hj : j ∉ sitesOf x) :
    slope L (sitesOf x) y ≤ (π/a)^2 * base x j * exp (-2*pShift (sitesOf x) j y) := by
  rw [slope_formula hL hy,gate_log_ratio hj,gate_prod hL hx,← mul_prod_erase (sitesOf x)
    (fun k => ‖node j - node k‖^2) hy]
  have hu := derivative_scale ha hL hl (show j ≠ y from fun e => hj (e ▸ hy))
  rw [← mul_assoc ((π/a)^2),mul_assoc ((π/a)^2 * _)]
  exact mul_le_mul_of_nonneg_right hu (mul_nonneg (prod_nonneg fun _ _ => sq_nonneg _)
    (exp_pos _).le)

def LogControl (L t : ℕ) (β A C : ℝ) (T : Finset (Fin M)) : Prop :=
  ∀ y ∈ centers L t β A T, ∀ j ∉ T,
    zShift T j y ≤ C * psi (sep j y) ∧ -2*pShift T j y ≤ C * psi (sep j y)

theorem from_logs (ha : 0 < a) (hL : 0 < L) (hl : a/2 ≤ (L:ℝ)/M) (he : M%2=0)
    {x : Fin t → Fin M} (hx : Function.Injective x)
    (h : LogControl L t β A C (sitesOf x)) :
    Distort (sitesOf x) (centers L t β A (sitesOf x)) (base x)
      (slope L (sitesOf x)) C ((π/a)^2) := by
  constructor
  · intro y hy j hj
    exact (z_ratio he ((center_iff ..).mp hy).1 j).trans (Real.exp_le_exp.mpr (h y hy j hj).1)
  · intro y hy j hj
    exact (site_ratio ha hL hl hx ((center_iff ..).mp hy).1 hj).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h y hy j hj).2)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

def energyAt (M t s : ℕ) (β A : ℝ) :=
  energy s (eligible t s β A) (fun x : Fin t → Fin M => slope (t+s) (sitesOf x))

theorem physical_rule {γ : ℝ} {H : ℕ} (ha : 0 < a) (hL : 0 < t+s)
    (hl : a/2 ≤ ((t+s:ℕ):ℝ)/M) (he : M%2=0) (hg : 0 < γ) (hC : 0 ≤ C)
    (h : ((H+s-1:ℕ):ℝ) < (M:ℝ)/2 - β * M/2 - 5*γ*M)
    (hd : ∀ T : Finset (Fin M), T.card = t → LogControl (t+s) t β A C T) :
    ∃ V : (Fin t → Fin M) → Fin M → ℝ, (∀ x, Rule H s x (V x)) ∧
      2*amount C ((π/a)^2) γ * energyAt M t s β A ≤ meanPairs s V :=
  common_rule he hg hC (by positivity : 0 < (π/a)^2) h
    (fun x => slope (t+s) (sitesOf x)) (fun _ _ => sq_nonneg _)
    (fun _ hx => from_logs ha hL hl he hx (hd _ ((full_sites _).mpr hx)))

end Mimics.Quad

module
public import Mimics.BondMixture
@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts
open scoped Classical
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rate (J : Edges ι → ℝ) (e : Edges ι) := exp (J e) - 1
def tag (J : Edges ι → ℝ) (x : ι → Bool) (e : Edges ι) :=
  1 - exp (min 0 (J e) - if active x e then J e else 0)
def refresh (a : ι → ℝ) (x : ι → Bool) (y : Bonds ι) (i : ι) :=
  if incident y i then (if x i then (1:ℝ) else 0) else a i / (1+a i)

variable {a : ι → ℝ} {J : Edges ι → ℝ}
omit [Fintype ι] [DecidableEq ι] in
theorem tag_prob (J : Edges ι → ℝ) (x : ι → Bool) : Prob (tag J x) := by
  intro e
  unfold tag
  constructor
  · apply sub_nonneg.mpr; rw [exp_le_one_iff]
    split <;> exact sub_nonpos.mpr (by simp)
  · exact sub_le_self _ (exp_pos _).le

omit [Fintype ι] [DecidableEq ι] in
theorem tag_small (x : ι → Bool) (e : Edges ι) : tag J x e ≤ |J e| := by
  have h := add_one_le_exp (min 0 (J e) - if active x e then J e else 0)
  unfold tag
  cases hq : active x e <;> rcases le_total (J e) 0 with hu|hu <;> simp [hq,hu,abs_of_nonneg,abs_of_nonpos] at h ⊢ <;> linarith

omit [Fintype ι] [DecidableEq ι] in
theorem prob_refresh (ha : ∀ i, 0 ≤ a i) (x : ι → Bool) (y : Bonds ι) :
    Prob (refresh a x y) := by
  intro i
  unfold refresh
  split
  · split <;> simp
  · exact frac_prob (ha _)

theorem tag_balance (ha : ∀ i, 0 ≤ a i) (x z : ι → Bool) (y : Bonds ι) :
    gibbs a (rate J) x * trials (tag J x) y * trials (refresh a x y) z =
    gibbs a (rate J) z * trials (tag J z) y * trials (refresh a z y) x := by
  by_cases h : ∀ i, incident y i → x i = z i
  · have site (i : ι) :
        fac (a i) (x i) * coin (refresh a x y i) (z i) =
        fac (a i) (z i) * coin (refresh a z y i) (x i) := by
      by_cases hi : incident y i
      · simp [refresh,hi,h i hi]
      have := ha i
      cases hx : x i <;> cases hz : z i <;> simp [fac,refresh,hi,coin] <;>
        field_simp <;> ring
    have edge (e : Edges ι) :
        fac (1 + rate J e) (active x e) * coin (tag J x e) (y e) =
        fac (1 + rate J e) (active z e) * coin (tag J z e) (y e) := by
      cases hy : y e
      · cases hx : active x e <;> cases hz : active z e <;>
          simp [coin,tag,fac,rate,hx,hz,exp_sub] <;> field_simp
      · have he : active x e = active z e := by
          simp [active,h e.1 ⟨e,hy,.inl rfl⟩,h e.2 ⟨e,hy,.inr rfl⟩]
        simp [tag,he]
    unfold gibbs trials tensor
    rw [mul_assoc _ _ (∏ e, coin (tag J x e) (y e)), mul_right_comm,
      mul_assoc _ _ (∏ e, coin (tag J z e) (y e)),mul_right_comm (∏ i, fac (a i) (z i))]
    simp only [← prod_mul_distrib,site,edge]
  push Not at h
  obtain ⟨i,hi,hd⟩ := h
  have hz : trials (refresh a x y) z = 0 := by
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hz : z i <;> simp_all [refresh,coin]
  have hx : trials (refresh a z y) x = 0 := by
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hz : z i <;> simp_all [refresh,coin]
  rw [hz,hx,mul_zero,mul_zero]

end Mimics.Seven

module

public import Mimics.OneExposure
public import Mimics.LayerScore

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle
variable {M L D : ℕ} {w : ℕ → ℝ} {ρ u : ℝ}
def center (D : ℕ) (w : ℕ → ℝ) (ρ : ℝ) (f : ℕ → ℝ) := dot D w f - total D w * ρ

theorem old_tail (hm : 0 < M) (he : M%2 = 0) (hl : L ≤ M) (a : ℕ) (hD : D ≤ M)
    (hw : W D w) (hu : 0 < u) (hd : 0 < energy D w) (ρ : ℝ) :
    Pr (prob M L) (fun T => V D w + |rate M L-ρ| *total D w + u*√(energy D w)/2 <
      |center D w ρ (A a D T)|) ≤ 2*exp (-(u^2)/32) := by
  obtain ⟨F,hf,hg,hx⟩ := layer_score hm he hl a hD hw
  have hi := charges_sq hm a hD w
  have ht := Cover.cycle_tail hm hl hf (by rw [hi]; positivity)
    (show 0 < u*√(energy D w)/2 by positivity)
  rw [hi,show -((u*√(energy D w)/2)^2)/(2*(4*energy D w)) = -(u^2)/32 by
    rw [div_pow,mul_pow,sq_sqrt hd.le]; field_simp; ring,← pr_eq] at ht
  refine (monoPr (prob_law hm hl) ?_).trans ht
  intro T h
  change _ < |F T - E (prob M L) F|
  have hi' := hg T
  have h0 : 0 ≤ total D w := sum_nonneg fun i _ => hw.1 _
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self (rate M L-ρ)) h0
  have h2 := mul_le_mul_of_nonneg_right (neg_le_abs (rate M L-ρ)) h0
  unfold center at h
  rw [lt_abs] at h ⊢
  rcases h with h|h
  · left; linarith [hi'.2,hx.1]
  · right; linarith [hi'.1,hx.2]

variable {β ι : Type} [Fintype β] [Fintype ι] [DecidableEq ι]
def Pairs (D : ℕ) (R : ι → Finset ℕ) :=
  (∀ i, R i ⊆ range D ∧ (R i).card ≤ 2) ∧
  (Set.univ : Set ι).PairwiseDisjoint R
def coeff (R : ι → Finset ℕ) (w : ℕ → ℝ) (i : ι) := ∑ j ∈ R i, w j
def spread (R : ι → Finset ℕ) (f : ι → ℝ) (j : ℕ) :=
  ∑ i, if j ∈ R i then f i else 0

omit [DecidableEq ι] in
theorem coeff_sq {R : ι → Finset ℕ} (hr : Pairs D R) (w : ℕ → ℝ) :
    ∑ i, coeff R w i ^ 2 ≤ 2*energy D w := by
  calc
    _ ≤ ∑ i, 2*(∑ j ∈ R i, w j^2) := by
      refine sum_le_sum fun i _ => ?_
      have ht := sum_mul_sq_le_sq_mul_sq (R i) (fun _ => (1:ℝ)) w
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (hr.1 i).2)
        (sum_nonneg fun j _ => sq_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum,← sum_biUnion (show (↑(univ : Finset ι) : Set ι).PairwiseDisjoint R by
        simpa using hr.2)]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (fun j hj => by obtain ⟨i,_,h⟩ := mem_biUnion.mp hj; exact (hr.1 i).1 h)
        (fun _ _ _ => sq_nonneg _)) (by norm_num)

omit [DecidableEq ι] in
theorem spread_dot {R : ι → Finset ℕ} (hr : Pairs D R) (w : ℕ → ℝ) (f : ι → ℝ) :
    dot D w (spread R f) = ∑ i, coeff R w i*f i := by
  simp only [dot,spread,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_ite,mul_zero,← sum_filter,coeff,sum_mul]
  congr 1
  ext j
  exact mem_filter.trans (and_iff_right_of_imp fun h => (hr.1 i).1 h)

variable (B : Exposure β ι (prob M L)) (s : β → ι → ℝ) (a D : ℕ) (R : β → ι → Finset ℕ)
def drift (b : β) := spread (R b) (fun i => delta (B.p b i) (s b i))
def err (ρ : ℝ) (x : Draw β ι) (j : ℕ) :=
  A a D (old B x) j - ρ + spread (R x.1)
    (fun i => bit (flipUp (x.2 i)) - delta (B.p x.1 i) (s x.1 i)) j

theorem err_eq (hr : ∀ b, Pairs D (R b)) (ρ : ℝ) (x : Draw β ι) (w : ℕ → ℝ) :
    dot D w (err B s a D R ρ x) = center D w ρ (A a D (old B x)) +
      noise (fun i => delta (B.p x.1 i) (s x.1 i)) (coeff (R x.1) w) (flipUp ∘ x.2) := by
  unfold noise
  simp only [Function.comp_apply]
  rw [← spread_dot (hr x.1) w (fun i => bit (flipUp (x.2 i)) - delta (B.p x.1 i) (s x.1 i))]
  simp only [center,dot,err,total,mul_add,mul_sub,sum_sub_distrib,sum_add_distrib,sum_mul]

end Mimics.Cuts

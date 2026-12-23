module

public import Mimics.Classification110
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

variable {g : ℝ → ℝ} {a' b' m' : ℝ} {Z Y : List ℝ}

open Scalar Pattern
variable {M L r : ℕ} {i : ℤ}

open Work2 Work2.Cutoffs Work2.Model
variable {B : ℝ} {o : ℤ}

theorem reserve_power (hN : (16:ℝ) ≤ N) :
    64 * exp (-232*log N) ≤ (1/(N:ℝ)^76)*(1/4) := by
  have hp : (0:ℝ) < N := by linarith
  rw [neg_mul,Real.exp_neg,show 232*log N = (↑(232:ℕ):ℝ) * log N by norm_num,
    Real.exp_nat_mul,Real.exp_log hp,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have h : 256 ≤ (N:ℝ)^156 := by
    have h1 : (N:ℝ)^2 ≤ (N:ℝ)^156 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  rw [show (N:ℝ)^232=(N:ℝ)^76*(N:ℝ)^156 by ring]
  field_simp
  linarith

theorem line_combine {v' w' : ℝ} (hN : (1024:ℝ) ≤ N) (he : M=N^7)
    (hv : 0 ≤ v')
    (ha : u ≤ exp (24*N) * v')
    (hb : |(o:ℝ)| ≤ M/2 → u ≤ exp (-232*log N) * v')
    (hc : 1/4 ≤ w') :
    u * localWindow N ((o:ℝ)/M) ≤ (1/(N:ℝ)^76 / (1+|(o:ℝ)|/(N:ℝ)^7)^6) * (v' * w') := by
  have hp : (16:ℝ) ≤ N := by linarith
  have hn : 16 ≤ N := by exact_mod_cast hp
  have hM : (0:ℝ) < M := by rw [he,Nat.cast_pow];positivity
  let t := (o:ℝ)/M
  have he' : |t| = |(o:ℝ)| / (N:ℝ)^7 := by
    rw [show t=(o:ℝ)/M from rfl,abs_div,abs_of_pos hM,he,Nat.cast_pow]
  rw [←he',div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
  calc
    u * (localWindow N t * (1+|t|)^6) ≤ 64 * exp (-232*log N) * v' := by
      rcases le_total |(o:ℝ)| (M/2) with hl|hl
      · exact (mul_le_mul (hb hl) (local_high hn t)
          (mul_nonneg (local_nn _ _) (by positivity)) (by positivity)).trans_eq (by ring)
      have ht : 1/2 ≤ |t| := by
        unfold t;rw [abs_div,abs_of_pos hM,le_div_iff₀ hM];linarith
      apply (mul_le_mul ha (local_far hn ht) (mul_nonneg (local_nn _ _) (by positivity))
        (by positivity)).trans
      convert mul_le_mul_of_nonneg_right (exponent_far hN)
        (by positivity : 0 ≤ 64*v') using 1 <;> ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right (reserve_power hp) hv).trans
      rw [mul_assoc,mul_comm (1/4:ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hv) (by positivity)

theorem line_gain (hN : (1024:ℝ) ≤ N) (o : ℤ) :
    (1/(N:ℝ)^76 / (1+|(o:ℝ)|/(N:ℝ)^7)^6) ≤
    1/(N:ℝ)^40 / (1+|(o:ℝ)|/(N:ℝ))^6 := by
  have hp : 0 < (N:ℝ) := by linarith
  rw [div_div,div_div]
  have he : 1+|(o:ℝ)|/N ≤ (N:ℝ)^6*(1+|(o:ℝ)|/(N:ℝ)^7) := by
    rw [mul_add,mul_one,show (N:ℝ)^6*(|(o:ℝ)|/(N:ℝ)^7) = |(o:ℝ)|/N by field_simp]
    gcongr
    exact one_le_pow₀ (by linarith)
  apply one_div_le_one_div_of_le (by positivity)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 6)
    (by positivity : 0 ≤ (N:ℝ)^40)).trans
  exact le_of_eq (by ring)

def factorPair (M k : ℕ) (s x : ℝ) : ℝ :=
  let u := (x-s)/M
  π*u * ∏ j ∈ range k, ((1-u/((j:ℝ)+1))*(1+u/((j:ℝ)+1)))

def linearProduct (M k : ℕ) (Z : List ℝ) (x : ℝ) :=
  (Z.map fun s => factorPair M k s x).prod

theorem euler_limit (M : ℕ) (s x : ℝ) :
    Tendsto (fun k => factorPair M k s x) atTop (𝓝 (factor M s x)) := by
  have he (u v : ℝ) : (1-u/v)*(1+u/v) = 1-u^2/v^2 := by rw [← div_pow];ring
  simp only [factorPair,he,factor,Cycle.angle,← mul_div_assoc]
  simpa only [← mul_div_assoc] using Real.tendsto_euler_sin_prod ((x-s)/M)

theorem linear_limit (M : ℕ) (Z : List ℝ) (x : ℝ) :
    Tendsto (fun k => linearProduct M k Z x) atTop (𝓝 (mask M Z x)) := by
  induction Z with
  | nil => exact tendsto_const_nhds
  | cons s Z ih => exact (euler_limit M s x).mul ih

open scoped FourierTransform
def LineTest (b : ℝ) (N n : ℕ) (S : Finset ℤ) :=
  ∃ (Z : List ℝ) (f : SchwartzMap ℝ ℂ),
    (∀ x : ℝ, Tendsto (fun k => linearProduct (N^7) k Z x * localWindow N (x/(N:ℝ)^7))
      atTop (𝓝 (f x).re)) ∧ (∀ x, (f x).im = 0) ∧
    (∃ d < b, tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Set.Icc (-d) d) ∧
    (∀ j : ℤ, 0 ≤ (f j).re) ∧ (∀ i ∈ S, 0 < (f i).re) ∧
    (∀ j ∈ win n, j ∉ S → f j = 0) ∧
    ∃ i ∈ S, (∀ k ∈ S, (f i).re ≤ (f k).re) ∧
      ∀ j ∉ win n, (f j).re / (f i).re ≤ 1/(N:ℝ)^40 / (1+|(j:ℝ)|/(N:ℝ))^6

theorem line_test (hN : (1024:ℝ) ≤ N) (he : M=N^7) (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (hs : S ⊆ win n) (ht : S.Nonempty)
    (hz : RoundedProduct N n K M ρ S Z) : LineTest ((1-ρ)/2) N n S := by
  have hM : 0 < M := by rw [he];exact pow_pos (Nat.cast_pos (α:=ℝ) |>.mp (by linarith)) _
  have h := local_test one_pos (show (1-ρ)/2=1*((1-ρ)/2) by ring) hN he hn hk hm hs hz
  have hw := (local_width one_pos hM N).list one_pos hM Z 0
  obtain ⟨f,hf,hb⟩ := hw
  simp only [div_one,add_zero] at hf hb
  have hval (j : ℤ) : (f j).re = testSeq N M Z j := by rw [hf];rfl
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S (testSeq N M Z) ht
  refine ⟨Z,f,?_,fun x => by rw [hf];rfl,⟨_,round_width (by linarith : (16:ℝ) ≤ N) he hz.count,?_⟩,
    fun j => by rw [hval];exact h.nn j,fun j hj => by rw [hval];exact h.pos j hj,?_,i,hi,?_,?_⟩
  · intro x
    rw [hf,← Nat.cast_pow,← he]
    exact (linear_limit M Z x).mul_const _
  · rw [←SchwartzMap.fourier_coe]
    apply closure_minimal _ isClosed_Icc
    intro ξ hξ
    exact abs_le.mp (le_of_not_gt fun h' => hξ (hb ξ h'))
  · intro j hj h'
    rw [hf]
    change (testSeq N M Z j : ℂ) = 0
    rw [h.vanish j hj h',Complex.ofReal_zero]
  · intro k hk'
    rw [hval,hval];exact hmin k hk'
  intro j hj
  rw [hval,hval,div_le_iff₀ (h.pos i hi)]
  have hp : (16:ℝ) ≤ N := by linarith
  obtain ⟨hu,ht⟩ := mask_ratio hp he hn hk hm hs hz hi hj
  exact (line_combine hN he (hz.nn i) hu ht (local_low hp he hn (hs hi))).trans
    (mul_le_mul_of_nonneg_right (line_gain hN j) (h.pos i hi).le)

variable {P : Measure Counts}
theorem symmetric_windows (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c C H : ℝ, 0<c ∧ 0<C ∧ 1 ≤ H ∧ ∀ᶠ N : ℕ in atTop,
      exp (-4*H^2)/12 ≤ P.real (rawUnion (dyadicFamily N H (rho P) c C) N) ∧
      ∀ n ∈ Icc N (2*N), ∀ S ∈ dyadicFamily N H (rho P) c C n,
        S ⊆ win n ∧ S.Nonempty ∧ LineTest (threshold P) N n S := by
  obtain ⟨c,C,H,hc,hC,hH,hu⟩ := dyadic_masks_seven ha hp
  refine ⟨c,C,H,hc,hC,hH,?_⟩
  filter_upwards [hu] with N h
  refine ⟨h.1,?_⟩
  intro n hn S hS
  have hs := dyadic_family_iff.mp hS
  obtain ⟨_,hk,_,hm,hN,Z,hz⟩ := h.2 n hn S hs
  exact ⟨hs.1,hs.2.1,line_test hN rfl (mem_Icc.mp hn).2 hk hm hs.1 hs.2.1 hz⟩

end Mimics.Endpoint

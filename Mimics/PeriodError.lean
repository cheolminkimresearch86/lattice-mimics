module

public import Mimics.IntegerTip
public import Mimics.ClipRemote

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

open Mimics.Quad Mimics.Cycle

def major (N : ℕ) (h : ℝ → ℝ) (x z : ℝ) :=
  |h z| * (16/(N:ℝ)) + 16*(N:ℝ) * spike (1/(2*N)) (x-z) +
    (2880*(N:ℝ)^2*log N * tails N z + 144 * spike 1 (x-z))

theorem period_error (hN : (16:ℝ) ≤ N) (he : M=N^7) (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hx : |(i:ℝ)| ≤ M/2) (hy : (i:ℝ)-z ≠ 0) :
    let Z := adjustment N n K ρ S
    |Z z * (clipJ N M i z-log |(i:ℝ)-z|-shiftLog M i)| ≤ major N Z i z := by
  intro Z
  have hp : (0:ℝ) < N := by linarith
  have h0 := large_log hN
  have h1 := spike_nn one_pos hy
  have h2 := spike_nn (by positivity : (0:ℝ) < 1/(2*N)) hy
  have h3 : 0 ≤ tails N z := by rw [tails_val];split <;> positivity
  obtain ⟨hl,hu⟩ := wide_period hN he
  rw [abs_mul,major]
  rcases le_or_gt |z| ((N:ℝ)^4) with hz|hz
  · have h : z ∈ Set.Ioc (-(M/2:ℝ)) (M/2) := Set.Ioo_subset_Ioc_self (abs_lt.mp (hz.trans_lt hu))
    rw [clipJ,Set.indicator_of_mem h]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply (mul_le_mul_of_nonneg_left (clip_near hN he hx hz hy) (abs_nonneg (Z z))).trans
    rw [mul_add]
    exact add_le_add le_rfl (clipped_spike hN hn hk hm hy)
  apply le_add_of_nonneg_of_le (by positivity)
  have hz0 : 0 < |z| := by linarith
  have hr := radius_le hn hk
  have hh : |Z z| ≤ 144*(N:ℝ)^2/|z|^2 :=
    ((field_bounds hn hk hm S).2.2.2.1 z (by linarith)).2 (by linarith)
  have hh' : |Z z| ≤ 144 := by
    apply hh.trans
    rw [div_le_iff₀ (by positivity)]
    have hu : (N:ℝ) ≤ |z| := by linarith
    gcongr
  apply (mul_le_mul_of_nonneg_left (remote_log hN he hx hz hy) (abs_nonneg (Z z))).trans
  rw [mul_add]
  apply add_le_add _ (mul_le_mul_of_nonneg_right hh' h1)
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 20*log N * |z|^(1/2:ℝ))).trans
  rw [tails_val,ite_eq_left hz,←tail_transfer hz0]
  exact le_of_eq (by ring)

theorem major_area (hN : (16:ℝ) ≤ N) (hi : Integrable h) (ht : (∫ z, |h z|) ≤ 24*N)
    (x : ℝ) : Integrable (major N h x) ∧ (∫ z, major N h x z) ≤ 12300*log N := by
  have hp : (0:ℝ) < N := by linarith
  obtain ⟨ha,ha'⟩ := spike_area (by positivity : (0:ℝ)<1/(2*N))
  obtain ⟨hb,hb'⟩ := tails_area hp
  obtain ⟨hc,hc'⟩ := spike_area one_pos
  have hi1 := hi.abs.mul_const (16/(N:ℝ))
  have hi2 := (ha.comp_sub_left x).const_mul (16*(N:ℝ))
  have hi3 := hb.const_mul (2880*(N:ℝ)^2*log N)
  have hi4 := (hc.comp_sub_left x).const_mul 144
  refine ⟨(hi1.add hi2).add (hi3.add hi4),?_⟩
  unfold major
  rw [integral_add (f:=fun z => |h z| *(16/N)+16*(N:ℝ)*spike (1/(2*N)) (x-z))
    (g:=fun z => 2880*(N:ℝ)^2*log N*tails N z+144*spike 1 (x-z))
    (hi1.add hi2) (hi3.add hi4),integral_add hi1 hi2,integral_add hi3 hi4,
    integral_mul_const,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub_left_eq_self,integral_sub_left_eq_self,ha',hb',hc']
  have h0 := large_log hN
  field_simp
  nlinarith

end Mimics.Endpoint

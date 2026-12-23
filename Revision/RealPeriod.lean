module
public import Revision.Regions
public import Revision.Tips
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Mimics.Endpoint.Seam
open Mimics.Quad Mimics.Cycle
set_option maxHeartbeats 1400000
variable {x : ℝ} {N n K M : ℕ} {ρ : ℝ}

theorem remainder_meas (M : ℕ) (x : ℝ) : Measurable (remainder M x) := by
  have ht : Measurable (truncatedDomain M x) :=
    (show Measurable (fun z => circleLog M (x-z)) by unfold circleLog sn angle;fun_prop).indicator
      measurableSet_Ioc
  exact (ht.sub (show Measurable (fun z => log |x-z|) by fun_prop)).sub measurable_const

/-- Unclipped period potential, including the real seam and both tips. -/
theorem uniform_period (hN : (16:ℝ) ≤ N) (hM : 96*(N:ℝ) ≤ M)
    (hn : n ≤ 2*N) (hk : K < N) (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hx : |x| ≤ M/2) (S : Finset ℤ) :
    let Z := adjustment N n K ρ S
    IntegrableOn (fun z => Z z * circleLog M (x-z)) (Ioc (-(M/2:ℝ)) (M/2)) ∧
    |(∫ z in -(M/2:ℝ)..(M/2), Z z * circleLog M (x-z)) -
      potential (radius n K) (field N n K ρ S) x| ≤ 600000*(N:ℝ)^2*(1+log M)/M := by
  intro Z
  have h16 : (16:ℝ) ≤ M := by linarith
  obtain ⟨hi,h0,ht,hb,_,_⟩ := field_bounds hn hk hm S
  change Integrable Z at hi
  change (∫ z, |Z z|) ≤ 24*N at ht
  have hu (z : ℝ) (hz : 6*(N:ℝ) ≤ |z|) : |Z z| ≤ 144*(N:ℝ)^2/|z|^2 := by
    have hr := radius_le hn hk
    exact (hb z (by linarith)).2 (by linarith)
  obtain ⟨ha,ha'⟩ := majorant_area h16 hi ht x
  have hdom : ∀ᵐ z ∂volume, ‖Z z * remainder M x z‖ ≤ majorant N M Z x z := by
    filter_upwards [volume.ae_ne x,volume.ae_ne (x+M),volume.ae_ne (x-M)] with z hy hy' hy''
    rw [Real.norm_eq_abs]
    exact estimate h16 (by linarith) hM hx (hu z) (sub_ne_zero.mpr hy.symm)
      (sub_ne_zero.mpr hy'.symm) (sub_ne_zero.mpr hy''.symm)
  have hd : Integrable (fun z => Z z * remainder M x z) :=
    ha.mono' (hi.aestronglyMeasurable.mul (remainder_meas M x).aestronglyMeasurable) hdom
  obtain ⟨hg,hg'⟩ := line_potential (positive_radius n K) (by norm_num) (field_bdd hm n K S) x
  change Integrable (fun z => Z z * log |x-z|) at hg
  have hh : (∫ z, Z z * log |x-z|) = _ := hg'
  have ho := hi.mul_const (offset M x)
  have hz : (∫ z, Z z * offset M x) = 0 := by
    rw [integral_mul_const,show (∫ z, Z z) = 0 from h0,zero_mul]
  let F (z : ℝ) := Z z * circleLog M (x-z)
  let I := Ioc (-(M/2:ℝ)) (M/2)
  have he : I.indicator F = (fun z => Z z * remainder M x z) +
      (fun z => Z z * log |x-z|) + (fun z => Z z * offset M x) := by
    funext z
    simp only [F,I,Pi.add_apply,remainder,truncatedDomain,indicator_mul_right]
    ring
  have hi' : Integrable (I.indicator F) := he.symm ▸ ((hd.add hg).add ho)
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mp hi',?_⟩
  rw [intervalIntegral.integral_of_le (by linarith : -(M/2:ℝ) ≤ M/2),
    ←integral_indicator measurableSet_Ioc]
  change |(∫ z, I.indicator F z) - _| ≤ _
  rw [he,integral_add' (hd.add hg) ho,integral_add' hd hg,hz,hh,add_zero,add_sub_cancel_right,
    ←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae hd.norm ha hdom).trans ha')

theorem period_seventh (hN : (16:ℝ) ≤ N) (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hx : |x| ≤ ((N^7:ℕ):ℝ)/2) (S : Finset ℤ) :
    let T := N^7
    |(∫ z in -(T/2:ℝ)..(T/2), adjustment N n K ρ S z * circleLog T (x-z)) -
      potential (radius n K) (field N n K ρ S) x| ≤ 600000*(N:ℝ)^2*(1+log T)/T := by
  have hM : 96*(N:ℝ) ≤ ((N^7:ℕ):ℝ) := by
    push_cast
    have hh : (N:ℝ)^3 ≤ (N:ℝ)^7 := by gcongr <;> linarith
    nlinarith [mul_le_mul_of_nonneg_right (show (96:ℝ) ≤ (N:ℝ)^2 by nlinarith) (Nat.cast_nonneg (α:=ℝ) N)]
  exact (uniform_period hN hM hn hk hm hx S).2
end Mimics.Endpoint.Seam

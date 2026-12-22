module

public import Mimics.PeriodError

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

theorem clip_integral (hN : 0 < N) (x : ℝ) (M : ℕ) (hh : Integrable h) :
    Integrable (fun z => h z * clipJ N M x z) ∧
      (∫ z, h z * clipJ N M x z) =
      ∫ z in -(M/2:ℝ)..(M/2), h z * clipLog N M (x-z) := by
  let f := fun z => h z * clipLog N M (x-z)
  have hf := (hh.intervalIntegrable (a:= -(M/2:ℝ)) (b:=M/2)).mul_continuousOn
    (show Continuous (fun z => clipLog N M (x-z)) from
      (clip_cont hN M).comp (continuous_const.sub continuous_id)).continuousOn
  have he : (fun z => h z * clipJ N M x z) =
      (Set.Ioc (-(M/2:ℝ)) (M/2)).indicator f := by
    funext z;simp [clipJ,f,Set.indicator]
  rw [he]
  refine ⟨hf.1.integrable_indicator measurableSet_Ioc,?_⟩
  rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le
    (by linarith [Nat.cast_nonneg (α:=ℝ) M])]

theorem period_integral (hN : (16:ℝ) ≤ N) (he : M=N^7) (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hx : |(i:ℝ)| ≤ M/2) (S : Finset ℤ) :
    |(∫ z in -(M/2:ℝ)..(M/2), adjustment N n K ρ S z * clipLog N M (i-z)) -
      potential (radius n K) (field N n K ρ S) i| ≤ 12300*log N := by
  let Z := adjustment N n K ρ S
  obtain ⟨hi,h0,ht,_,hb,_⟩ := field_bounds hn hk hm S
  obtain ⟨hg,hg'⟩ := hb i (not_tip i n K)
  change Integrable Z at hi
  have h1 := hi.mul_const (shiftLog M i)
  have hz : (∫ z, Z z * shiftLog M i) = 0 := by
    rw [integral_mul_const,show (∫ z, Z z) = 0 from h0,zero_mul]
  obtain ⟨hf,hf'⟩ := clip_integral (N:=N) (Nat.cast_pos (α:=ℝ) |>.mp (by linarith)) i M hi
  obtain ⟨ha,ha'⟩ := major_area hN hi ht i
  change Integrable (fun z => Z z * log |(i:ℝ)-z|) at hg
  have he' : (∫ z, Z z * log |(i:ℝ)-z|) = _ := hg'
  rw [←hf',←he',←sub_zero ((∫ z, Z z * clipJ N M i z) - _),←hz,
    ←integral_sub hf hg,←integral_sub (f:=fun z => Z z * clipJ N M i z - Z z * log |(i:ℝ)-z|)
      (hf.sub hg) h1,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ ha'
  apply integral_mono_ae ((hf.sub hg).sub h1).norm ha
  filter_upwards [volume.ae_ne (i:ℝ)] with z hz'
  simp only [Pi.sub_apply,Real.norm_eq_abs,←mul_sub]
  exact period_error hN he hn hk hm hx (sub_ne_zero.mpr hz'.symm)

end Mimics.Endpoint

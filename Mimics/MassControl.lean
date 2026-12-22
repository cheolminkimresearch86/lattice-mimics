module

public import Mimics.Lemma82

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

def Controls (p q : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, p ≤ x → x ≤ y → y ≤ q → |f y-f x| ≤ g y-g x

def evalRoots (Z : List ℝ) (f : ℝ → ℝ) := (Z.map f).sum
def Rounded (p q : ℝ) (h : ℝ → ℝ) (Z : List ℝ) : Prop :=
  (Z.length:ℝ) = (∫ u in p..q, h u) ∧
  ∀ f g : ℝ → ℝ, Continuous f → Controls p q f g →
    |evalRoots Z f - ∫ u in p..q, h u * f u| ≤ g q - g p

theorem Controls.sub (hv : Controls p q f g) (hl : p ≤ x) (hr : y ≤ q) :
    Controls x y f g := fun _ _ h1 h2 h3 => hv _ _ (hl.trans h1) h2 (h3.trans hr)

theorem Controls.incr (hv : Controls p q f g) (hl : p ≤ x) (hm : x ≤ y) (hr : y ≤ q) :
    g x ≤ g y := sub_nonneg.mp ((abs_nonneg _).trans (hv _ _ hl hm hr))

theorem eval_append (Z Y : List ℝ) (f : ℝ → ℝ) :
    evalRoots (Z++Y) f = evalRoots Z f + evalRoots Y f := by simp [evalRoots]

theorem join_rounded (hx : p ≤ x) (hy : x ≤ q)
    (ha : IntervalIntegrable h volume p x) (hb : IntervalIntegrable h volume x q)
    (hz : Rounded p x h Z) (hw : Rounded x q h Y) : Rounded p q h (Z++Y) := by
  constructor
  · rw [List.length_append,Nat.cast_add,hz.1,hw.1,intervalIntegral.integral_add_adjacent_intervals ha hb]
  intro f g hf hg
  rw [eval_append,←intervalIntegral.integral_add_adjacent_intervals
    (ha.mul_continuousOn hf.continuousOn) (hb.mul_continuousOn hf.continuousOn)]
  have h1 := hz.2 f g hf (hg.sub le_rfl hy)
  have h2 := hw.2 f g hf (hg.sub hx le_rfl)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1,h2]

theorem median_half (hp : p ≤ q) (hi : IntervalIntegrable h volume p q)
    (hn : ∀ u ∈ Set.Ioo p q, 0 ≤ h u) (hm : (∫ u in p..q, h u) ≤ 1)
    (hf : Continuous f) (he : 0 ≤ A) (hh : ∀ u ∈ Set.Ioo p q, |a-f u| ≤ A) :
    |(∫ u in p..q, h u)*a - ∫ u in p..q, h u*f u| ≤ A := by
  have huv := hi.mul_continuousOn (hf.continuousOn (s:=Set.uIcc p q))
  rw [←intervalIntegral.integral_mul_const,←intervalIntegral.integral_sub (hi.mul_const a) huv,
    ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm hp).trans
  apply (intervalIntegral.integral_mono_on_of_le_Ioo hp ((hi.mul_const a).sub huv).norm
    (hi.mul_const A) ?_).trans
  · rw [intervalIntegral.integral_mul_const]
    exact mul_le_of_le_one_left he hm
  intro u hu
  rw [Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg (hn u hu)]
  exact mul_le_mul_of_nonneg_left (hh _ hu) (hn u hu)

theorem rounded_median (hl : p ≤ x) (hr : x ≤ q)
    (hi : IntervalIntegrable h volume p q) (hn : ∀ u ∈ Set.Ioo p q, 0 ≤ h u)
    (hm : m ≤ 2) (h1 : (∫ u in p..x, h u) = (m:ℝ)/2)
    (h2 : (∫ u in x..q, h u) = (m:ℝ)/2) :
    Rounded p q h (List.replicate m x) := by
  have ha := ordered_interval hi le_rfl hl hr
  have hb := ordered_interval hi hl hr le_rfl
  have hu : (m:ℝ)/2 ≤ 1 := by
    have hh : (m:ℝ) ≤ 2 := by exact_mod_cast hm
    linarith
  constructor
  · rw [List.length_replicate,←intervalIntegral.integral_add_adjacent_intervals ha hb,h1,h2];ring
  intro f g hf hg
  have he := median_half (a:=f x) hl ha (fun u hv => hn u ⟨hv.1,hv.2.trans_le hr⟩)
    (h1.le.trans hu) hf (sub_nonneg.mpr (hg.incr le_rfl hl hr)) (fun u hv =>
      (hg u x hv.1.le hv.2.le hr).trans (sub_le_sub_left (hg.incr le_rfl hv.1.le
        (hv.2.le.trans hr)) _))
  have hj := median_half (a:=f x) hr hb (fun u hv => hn u ⟨hl.trans_lt hv.1,hv.2⟩)
    (h2.le.trans hu) hf (sub_nonneg.mpr (hg.incr hl hr le_rfl)) (fun u hv => by
      rw [abs_sub_comm]
      exact (hg x u hl hv.1.le hv.2.le).trans (sub_le_sub_right
        (hg.incr (hl.trans hv.1.le) hv.2.le le_rfl) _))
  rw [evalRoots,List.map_replicate,List.sum_replicate,nsmul_eq_mul,
    ←intervalIntegral.integral_add_adjacent_intervals (ha.mul_continuousOn hf.continuousOn)
      (hb.mul_continuousOn hf.continuousOn)]
  rw [h1,abs_le] at he
  rw [h2,abs_le] at hj
  rw [abs_le];constructor <;> linarith only [he,hj]

end Mimics.Endpoint

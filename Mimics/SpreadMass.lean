module

public import Mimics.DoubleMedian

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

def Budgeted (p q : ℝ) (h : ℝ → ℝ) (Z : List ℝ) (M : ℝ) : Prop :=
  |(Z.length:ℝ) - ∫ u in p..q, h u| ≤ M ∧
  ∀ (f g : ℝ → ℝ) (B : ℝ), 0 ≤ B → Continuous f → Controls p q f g →
    (∀ x, |f x| ≤ B) →
    |evalRoots Z f - ∫ u in p..q, h u * f u| ≤ g q - g p + M*B

theorem Rounded.exact (hz : Rounded p q h Z) : Budgeted p q h Z 0 := by
  refine ⟨by rw [hz.1,sub_self,abs_zero],fun f g _ _ hf hg _ => ?_⟩
  rw [zero_mul,add_zero]; exact hz.2 _ _ hf hg

theorem join_budget (hx : p ≤ x) (hy : x ≤ q)
    (ha : IntervalIntegrable h volume p x) (hb : IntervalIntegrable h volume x q)
    (hz : Budgeted p x h Z a) (hw : Budgeted x q h Y s) : Budgeted p q h (Z++Y) (a+s) := by
  constructor
  · rw [List.length_append,Nat.cast_add,←intervalIntegral.integral_add_adjacent_intervals ha hb]
    have h1 := abs_le.mp hz.1
    have h2 := abs_le.mp hw.1
    rw [abs_le];constructor <;> linarith only [h1,h2]
  intro f g B hB hf hg hB'
  rw [eval_append,←intervalIntegral.integral_add_adjacent_intervals
    (ha.mul_continuousOn hf.continuousOn) (hb.mul_continuousOn hf.continuousOn)]
  have h1 := abs_le.mp (hz.2 f g B hB hf (hg.sub le_rfl hy) hB')
  have h2 := abs_le.mp (hw.2 f g B hB hf (hg.sub hx le_rfl) hB')
  rw [abs_le];constructor <;> linarith only [h1,h2]

theorem budget_perturb (hp : p ≤ q) (hi : IntervalIntegrable h volume p q)
    (ha : 0 ≤ a) (ht : a*(q-p) ≤ 2) (hz : Rounded p q (fun u => h u + a) Z) :
    Budgeted p q h Z 2 := by
  constructor
  · rw [hz.1,intervalIntegral.integral_add hi intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hp) ha),mul_comm]
    exact ht
  intro f g B hB hf hg hb
  have he := hz.2 f g hf hg
  simp only [add_mul,intervalIntegral.integral_add (hi.mul_continuousOn hf.continuousOn)
    ((hf.intervalIntegrable _ _).const_mul a),intervalIntegral.integral_const_mul] at he
  have hd := bounded_piece hb p q
  rw [abs_of_nonneg (sub_nonneg.mpr hp)] at hd
  have hu : |a*(∫ u in p..q, f u)| ≤ 2*B := by
    rw [abs_mul,abs_of_nonneg ha]
    apply (mul_le_mul_of_nonneg_left hd ha).trans
    linarith only [mul_le_mul_of_nonneg_right ht hB]
  rw [abs_le] at hu he ⊢
  constructor <;> linarith only [hu,he]

theorem spread_mass (hp : p < q) (hi : IntervalIntegrable h volume p q)
    (hn : ∀ u ∈ Set.Ioo p q, 0 ≤ h u) :
    ∃ a : ℝ, 0 ≤ a ∧ a*(q-p) < 2 ∧ ∃ Y : List ℝ,
      Y.length = ⌈(∫ u in p..q, h u)/2⌉₊ ∧
      (∀ z ∈ Y, z ∈ Set.Icc p q) ∧
      Rounded p q (fun u => h u + a) (pairs Y) ∧ Budgeted p q h (pairs Y) 2 := by
  let M := ∫ u in p..q, h u
  have hm : 0 ≤ M := by
    have hh := intervalIntegral.integral_mono_on_of_le_Ioo hp.le
      (intervalIntegrable_const (c:=(0:ℝ))) hi hn
    simpa [M] using hh
  let r := ⌈M/2⌉₊
  let a := (2*(r:ℝ)-M)/(q-p)
  have ht := sub_pos.mpr hp
  have hl : M/2 ≤ r := Nat.le_ceil _
  have hu : (r:ℝ) < M/2+1 := Nat.ceil_lt_add_one (by positivity)
  have ha : 0 ≤ a := div_nonneg (by linarith) ht.le
  have he : a*(q-p)=2*(r:ℝ)-M := div_mul_cancel₀ _ ht.ne'
  have hh : a*(q-p) < 2 := by linarith
  have hs : (∫ u in p..q, h u + a) = 2*(r:ℝ) := by
    rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const,
      smul_eq_mul,mul_comm (q-p),he]
    change M + _ = _
    ring
  obtain ⟨Y,hy,hY,hz⟩ := round_segment hp.le (hi.add intervalIntegrable_const)
    (fun _ h => add_nonneg (hn _ h) ha) hs
  exact ⟨a,ha,hh,Y,hy,hY,hz,budget_perturb hp.le hi ha hh.le hz⟩

end Mimics.Endpoint

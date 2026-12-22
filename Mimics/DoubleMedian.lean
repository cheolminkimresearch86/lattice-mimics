module

public import Mimics.MassControl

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

def pairs (Y : List ℝ) := Y.flatMap fun z => [z,z]

theorem pairs_more (x : ℝ) (Y : List ℝ) : pairs (x::Y) = [x,x] ++ pairs Y := rfl
theorem pairs_length (Y : List ℝ) : (pairs Y).length = 2*Y.length := by
  induction Y with
  | nil => rfl
  | cons a Y ih => rw [pairs_more,List.length_append,ih,List.length_cons];simp;omega

theorem mass_point (hp : p ≤ q) (hi : IntervalIntegrable h volume p q)
    (ht : 0 ≤ t) (hu : t ≤ ∫ y in p..q, h y) :
    ∃ z ∈ Set.Icc p q, (∫ y in p..z, h y) = t ∧
      (∫ y in z..q, h y) = (∫ y in p..q, h y) - t := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hi Set.left_mem_uIcc
  rw [Set.uIcc_of_le hp] at hc
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hp hc (show t ∈ Set.Icc _ _ from
    ⟨by simpa using ht,hu⟩)
  dsimp only at he
  refine ⟨z,hz,he,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (ordered_interval hi le_rfl hz.1 hz.2) (ordered_interval hi hz.1 hz.2 le_rfl),he,add_sub_cancel_left]

theorem round_segment (hp : p ≤ q) (hi : IntervalIntegrable h volume p q)
    (hn : ∀ u ∈ Set.Ioo p q, 0 ≤ h u)
    (hm : (∫ y in p..q, h y) = 2*(m:ℝ)) :
    ∃ Y : List ℝ, Y.length = m ∧ (∀ z ∈ Y, z ∈ Set.Icc p q) ∧ Rounded p q h (pairs Y) := by
  induction m generalizing p with
  | zero =>
    refine ⟨[],rfl,by simp,?_⟩
    exact rounded_median (x:=p) le_rfl hp hi hn (by decide : 0 ≤ 2) (by simp) (by simpa using hm)
  | succ m ih =>
    rw [Nat.cast_succ] at hm
    obtain ⟨z,hz,hl,hr⟩ := mass_point hp hi (by norm_num : (0:ℝ) ≤ 2)
      (by rw [hm];linarith [Nat.cast_nonneg (α:=ℝ) m])
    have ha := ordered_interval hi le_rfl hz.1 hz.2
    have hb := ordered_interval hi hz.1 hz.2 le_rfl
    obtain ⟨x,hx,h1,h2⟩ := mass_point hz.1 ha zero_le_one (by rw [hl];norm_num)
    have hj : Rounded p z h [x,x] := rounded_median hx.1 hx.2 ha
      (fun u hu => hn _ ⟨hu.1,hu.2.trans_le hz.2⟩) (le_refl 2)
      (by rw [h1];norm_num) (by rw [h2,hl];norm_num)
    obtain ⟨Y,hy,hY,hw⟩ := ih hz.2 hb (fun u hu => hn _ ⟨hz.1.trans_lt hu.1,hu.2⟩) (by linarith)
    refine ⟨x::Y,by rw [List.length_cons,hy],?_,join_rounded hz.1 hz.2 ha hb hj hw⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨hx.1,hx.2.trans hz.2⟩
    exact ⟨hz.1.trans (hY u hu).1,(hY u hu).2⟩

end Mimics.Endpoint

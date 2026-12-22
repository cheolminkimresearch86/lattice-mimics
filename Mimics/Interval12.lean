module
public import Mimics.Minor12

@[expose] public section
noncomputable section
open MeasureTheory Mimics.Gaps
namespace Mimics.Cert
set_option maxHeartbeats 1600000

def errNumer := 22 * 22 * (unit + 22)^21
def baseD (m : ℕ) := scale^m * unit^22
def endNum (d : ℕ → ℤ) (m : ℕ) (s : ℤ) : ℤ :=
  partialZ d m * (unit^22 : ℕ) + s * m * errNumer * (scale^m : ℕ)
def places : ℕ := 10^32
def endpoints (d : ℕ → ℤ) (l h : ℕ) : Bool :=
  decide ((l:ℤ)*baseD 22 ≤ endNum d 22 (-1) * places) &&
  decide (endNum d 21 1 * places ≤ (h:ℤ)*baseD 21)

theorem delta_exact : delta = (errNumer:ℝ)/(unit:ℝ)^22 := by
  unfold delta rad eps errNumer
  push_cast
  have := unit_pos
  field_simp
  ring

theorem end_exact (d : ℕ → ℤ) (m : ℕ) (s : ℤ) :
    (endNum d m s:ℝ) / baseD m = (partialZ d m:ℝ) / (scale:ℝ)^m + s*m*delta := by
  rw [delta_exact]
  unfold endNum baseD
  push_cast
  have := unit_pos
  have := scale_pos
  field_simp

theorem baseD_pos (m : ℕ) : 0 < (baseD m:ℝ) := by
  unfold baseD
  have := scale_pos
  have := unit_pos
  positivity

theorem places_pos : 0 < (places:ℝ) := by unfold places;positivity

theorem certified {u v l h : ℕ} {r d : ℕ → ℤ} {k : ℕ → ℕ} {c : ℕ → ℕ → ℤ}
    (hw : entries u v r k = true) (hc : minors r d c = true) (hz : endpoints d l h = true)
    {P : Measure Counts} (hp : Sampled (u/(v:ℝ)) P) :
    l/(places:ℝ) ≤ threshold P ∧ threshold P ≤ h/(places:ℝ) := by
  simp only [endpoints,Bool.and_eq_true,decide_eq_true_eq] at hz
  have hl : l/(places:ℝ) ≤ (endNum d 22 (-1):ℝ)/baseD 22 := by
    rw [div_le_div_iff₀ places_pos (baseD_pos 22)]
    exact_mod_cast hz.1
  have hu : (endNum d 21 1:ℝ)/baseD 21 ≤ h/(places:ℝ) := by
    rw [div_le_div_iff₀ (baseD_pos 21) places_pos]
    exact_mod_cast hz.2
  rw [end_exact,Int.cast_neg,Int.cast_one] at hl
  rw [end_exact,Int.cast_one] at hu
  obtain ⟨hx,hy⟩ := vacancy (entry_spec hw).1 hp
  have he := (abs_le.mp (sum_error hw hc 22 le_rfl)).1
  have hf := (abs_le.mp (sum_error hw hc 21 (by decide))).2
  constructor
  · exact hl.trans (le_trans (by linarith only [he]) hx)
  · exact hy.trans (le_trans (by linarith only [hf]) hu)

end Mimics.Cert

module

public import Mimics.RootOrder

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

def Variation (p q : ℝ) (f : ℝ → ℝ) (A : ℝ) :=
  ∃ g : ℝ → ℝ, Controls p q f g ∧ g q-g p ≤ A

theorem Variation.glue (hx : p ≤ x) (hy : x ≤ q)
    (hl : Variation p x f a) (hr : Variation x q f s) : Variation p q f (a+s) := by
  obtain ⟨g,hg,hg'⟩ := hl
  obtain ⟨h,hh,hh'⟩ := hr
  let v := fun z => if z ≤ x then g z else g x + (h z - h x)
  have vl (z) (hz : z ≤ x) : v z = g z := ite_eq_left hz
  have vr (z) (hz : x ≤ z) : v z = g x + (h z-h x) := by
    rcases hz.eq_or_lt with rfl|hz
    · simp [v]
    exact ite_eq_right hz.not_ge
  refine ⟨v,?_,by rw [vl p hx,vr q hy];linarith⟩
  intro u z hu huz hz
  rcases le_total z x with h1|h1
  · rw [vl z h1,vl u (huz.trans h1)]
    exact hg u z hu huz h1
  rw [vr z h1]
  rcases le_total x u with h2|h2
  · rw [vr u h2]
    linarith [hh u z h2 huz hz]
  rw [vl u h2]
  exact (abs_sub_le _ (f x) _).trans (by linarith [hg u x hu h2 le_rfl,hh x z le_rfl h1 hz])

theorem Variation.incr (hf : MonotoneOn f (Set.Icc p q))
    (hb : ∀ x, |f x| ≤ A) : Variation p q f (2*A) := by
  refine ⟨f,fun x y hx h hy => ?_,by linarith [(abs_le.mp (hb p)).1,(abs_le.mp (hb q)).2]⟩
  exact (abs_of_nonneg (sub_nonneg.mpr (hf ⟨hx,h.trans hy⟩ ⟨hx.trans h,hy⟩ h))).le

theorem Variation.reflect (hv : Variation p q f A)
    (he : ∀ u ∈ Set.Icc (x-q) (x-p), h u = f (x-u)) : Variation (x-q) (x-p) h A := by
  obtain ⟨g,hg,hg'⟩ := hv
  refine ⟨fun y => -g (x-y),?_,by simp only [sub_sub_cancel];linarith⟩
  intro u v hu huv hv
  rw [he u ⟨hu,huv.trans hv⟩,he v ⟨hu.trans huv,hv⟩,abs_sub_comm]
  have hh := hg (x-v) (x-u) (by linarith) (by linarith) (by linarith)
  dsimp;linarith

theorem Variation.slice (hv : Variation p q f A)
    (hl : p ≤ x) (hm : x ≤ y) (hr : y ≤ q) : Variation x y f A := by
  obtain ⟨g,hg,hg'⟩ := hv
  exact ⟨g,hg.sub hl hr,by linarith [hg.incr le_rfl hl (hm.trans hr),hg.incr (hl.trans hm) hr le_rfl]⟩

end Mimics.Endpoint

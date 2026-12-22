module

public import Mimics.HoleLaw

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole

variable {B a : ℝ} {J : Measure Joint}

theorem moving_gap (hB : 0 < B) (ha : 0 < a) (hj : JointLaw J)
    (hm : Mimic B (physical ha J)) : a*(1+B) ≤ 1 := by
  have hl : a ≤ 1/(1+B) := by
    by_contra! hn
    obtain ⟨r,hr,F,hf,he,hp⟩ := negative_test (a := 0) (b := a) hB (by simpa using hn)
    have h : Through B (physical ha J) (2*r) := fun k hk _ => hm.2 k hk
    have hh := (lemma_3_1.2 a B ha hB r hr J hj h).2.1 F hf
    let _ := hj.1
    have hd := (frames hB hr h).1
    let z := ∫ x, F x * (sineDensity x : ℂ)
    have hl (n : ℤ) : -z.re ≤ ‖alignedError ha J F n‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [alignedError,Complex.sub_re]
      have heq : (∫ p, (seriesAt a F n (grid ha 0 p.2)).re ∂J) =
          (∫ p, seriesAt a F n (grid ha 0 p.2) ∂J).re := integral_re (hh.1 n)
      rw [← heq]
      exact neg_le_sub_iff_le_add.mpr (by
        change z.re ≤ (∫ p, (seriesAt a F n (grid ha 0 p.2)).re ∂J) + z.re
        apply le_add_of_nonneg_left
        apply integral_nonneg_of_ae
        filter_upwards [Alignment.base_ready hd] with p hready
        let G := translated F (fun _ => -(n:ℝ)*a)
        have hs := hready r G
        have hG : ⇑G = fun x => F (fun i => x i - (n:ℝ)*a) := by
          funext x
          simp [G,sub_eq_add_neg]
          rfl
        rw [hG] at hs
        unfold Alignment.base at hs
        unfold seriesAt Config.factorialSum
        rw [Complex.re_tsum hs]
        exact tsum_nonneg fun l => hp _ (fun i => gap_int ha p.2 n (l i)))
    have hneg : z.re < 0 := he
    have ht : Summable (fun _ : ℤ => (-z.re)^2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun i => pow_le_pow_left₀ (neg_nonneg.mpr hneg.le) (hl i) 2) hh.2
    exact (pow_ne_zero 2 (neg_pos.mpr hneg).ne') ((summable_const_iff _).mp ht)
  exact (le_div_iff₀ (by positivity : 0 < 1+B)).mp hl


theorem sharp (hB : 0 < B) :
    ∃ X, Mimic B X ∧ PrescribedHole X 0 (1/(1+B)) := by
  have ha : 0 < 1/(1+B) := by positivity
  obtain ⟨P,_,h⟩ := admissible_fixed ha hB (by rw [div_mul_cancel₀ _ (by positivity)])
  exact ⟨_,h 0,grid_hole ha P⟩

end Mimics.Hole

namespace Mimics

/-- Paper I, Theorem A. No product hypothesis enters the necessity proof. -/
theorem theorem_A : TheoremA := by
  intro B hB
  refine ⟨fun _ hm _ _ _ hh => Hole.prescribed hB hm hh,Hole.sharp hB,?_⟩
  intro a ha
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨J,hj,hm⟩
    exact Hole.moving_gap hB ha hj hm
  · intro hw
    obtain ⟨P,hp,hs⟩ := admissible_fixed ha hB hw
    obtain ⟨J,hj,he⟩ := Hole.zero_phase ha hp.1
    exact ⟨J,hj,he.symm ▸ hs 0⟩
  · intro hw θ _
    obtain ⟨P,hp,hs⟩ := admissible_fixed ha hB hw
    exact ⟨P,hp.1,hs θ⟩

end Mimics

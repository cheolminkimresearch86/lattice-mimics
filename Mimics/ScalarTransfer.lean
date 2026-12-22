module

public import Mimics.ScalarRecovery

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar


open Filter Topology
variable {M D : ℕ} {T : Finset (Fin M)} {w : Fin M → ℝ}

def perturb (T : Finset (Fin M)) (j : Fin M) :=
  signHigh T * ((-1:ℝ)^j.val * mask M (high T) j.val)

theorem perturb_pos (he : M%2 = 0) {j : Fin M} (hj : j ∈ T) : 0 < perturb T j := by
  rw [perturb,← mul_assoc]
  exact high_pos T he hj

theorem perturb_null (he : M%2 = 0) (hd : 2*D < M - oddCount T)
    {b : ℤ} (hb : |b| ≤ (D:ℤ)) : sums (perturb T) b = 0 := by
  have hz := high_test he (high T) (by rw [high_size];exact (sizes T he).1)
    (by rw [high_size];omega) hb
  simp only [sums,perturb,Complex.ofReal_mul,mul_assoc] at hz ⊢
  rw [← mul_sum,hz,mul_zero]

theorem transfer (he : M%2 = 0) (hw : OnComplement T w) (hd : 2*D < M - oddCount T) :
    ∃ v, (∀ j, 0 < v j) ∧ Match D w v := by
  have hc : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, 0 < w j + t * perturb T j := by
    rw [eventually_all]
    intro j
    by_cases hj : j ∈ T
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hw.1 _ hj,zero_add]
      exact mul_pos ht (perturb_pos he hj)
    · have hcon : Continuous (fun t : ℝ => w j + t * perturb T j) := by fun_prop
      exact (hcon.continuousAt.eventually (lt_mem_nhds (by simpa using hw.2 _ hj))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨t,ht⟩ := hc.exists
  refine ⟨_,ht,fun b hb => ?_⟩
  rw [sums_add,perturb_null he hd hb,mul_zero,add_zero]

/-- Proposition 4.1, with positivity on every site in the second clause. -/
theorem proposition_4_1 (he : M%2 = 0) (ht : T.Nonempty) (hw : OnComplement T w) (D : ℕ) :
    (Determined D w ↔ M - oddCount T ≤ 2*D) ∧
    (2*D < M - oddCount T → ∃ v, (∀ j, 0 < v j) ∧ Match D w v) := by
  refine ⟨⟨?_,recover he ht hw⟩,transfer he hw⟩
  intro h
  by_contra! hn
  obtain ⟨v,hv,hh⟩ := transfer he hw hn
  obtain ⟨j,hj⟩ := ht
  have hp := hv j
  rw [h v (fun j => (hv j).le) hh,hw.1 _ hj] at hp
  exact (lt_irrefl _ hp)

end Mimics.Scalar

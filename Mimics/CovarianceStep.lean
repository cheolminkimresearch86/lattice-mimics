module

public import Mimics.Covariance

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

variable {s : Family ι} {f w : Weight ι} {i j : ι}

theorem j_step (hw : ∀ t, 0 ≤ w t) (hp : Pair w s i j)
    (h1 : 0 < mass w (yes s j)) (h0 : 0 < mass w (no s j))
    (d1 : D w (yes s j) f i ≤ 0) (d0 : D w (no s j) f i ≤ 0)
    (hi : 0 < D w s f i) : D w s f j ≤ -D w s f i := by
  let v := mass w (yes s j) * mass w (no s j)
  let c := mass w (yes (yes s j) i) * mass w (no s j) -
    mass w (yes (no s j) i) * mass w (yes s j)
  have hc : c ≤ 0 := sub_nonpos.mpr hp
  have hv : 0 < v := mul_pos h1 h0
  have hl : -v ≤ c := by
    have hn := mul_nonneg (mass_nonneg w (yes (yes s j) i) hw) h0.le
    have ht := mul_le_mul_of_nonneg_right (yes_mass_le w (no s j) i hw) h1.le
    unfold c v
    linarith
  have he : v * D w s f i ≤ c * D w s f j := by
    unfold v c
    rw [decompose w s f i j]
    exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (mass_nonneg w s hw)
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h0.le d1)
        (mul_nonpos_of_nonneg_of_nonpos h1.le d0)))
  have hj : D w s f j < 0 := by
    by_contra! hh
    exact (mul_pos hv hi).not_ge (he.trans (mul_nonpos_of_nonpos_of_nonneg hc hh))
  have hb := he.trans (mul_le_mul_of_nonpos_right hl hj.le)
  apply (mul_le_mul_iff_right₀ hv).mp
  linarith

theorem not_varying (h : mass w (yes s j) = 0 ∨ mass w (no s j) = 0)
    (hw : ∀ t, 0 ≤ w t) : D w s f j = 0 := by
  have zero (t : Family ι) (h : mass w t = 0) : val w t f = 0 := by
    have he := (sum_eq_zero_iff_of_nonneg (fun x (_ : x ∈ t) => hw x)).mp h
    exact sum_eq_zero fun x hx => by rw [he x hx, zero_mul]
  rw [D_cross]
  rcases h with h|h <;> rw [zero _ h,h] <;> ring

theorem sum_D [Fintype ι] {r : ℕ} (h : ∀ t ∈ s, t.card = r) :
    ∑ j, D w s f j = 0 := by
  have sum (v : Weight ι) : (∑ i, mass v (yes s i)) = r * mass v s := by
    simp only [mass,yes,sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [← sum_filter, show univ.filter (· ∈ t) = t by ext; simp, sum_const, h _ ht, nsmul_eq_mul]
  unfold D
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, sum w]
  change mass w s * (∑ i, mass (fun t => w t * f t) (yes s i)) - _ = _
  rw [sum]
  unfold val mass
  ring

theorem D_two [Fintype ι] {k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∑ j, D w s f j = 0) (hi : 0 < D w s f i)
    (h0 : ∀ t, t ≠ i → D w s f t ≤ 0)
    (hj : D w s f j ≤ -D w s f i) (hk : D w s f k ≤ -D w s f i) : False := by
  have he : (∑ t, D w s f t) ≤ ∑ t ∈ ({i,j,k} : Finset ι), D w s f t :=
    sum_le_sum_of_subset_of_nonpos (subset_univ _) (fun t _ ht => h0 t (by
      intro he
      simp [he] at ht))
  simp [hij,hik,hjk] at he
  linarith

end Mimics.Cover

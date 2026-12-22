module

public import Mimics.Runs

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Mimics.Gaps
variable {a : ℝ} {P : Measure Counts}

theorem p_pos (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) (n : ℕ) :
    0 < p P n := by
  let _ := hp.1
  let u : Fin (n+2) := ⟨n+1,by omega⟩
  let S : Finset (Fin (n+2)) := {0,u}
  refine (Binary.counts_full_support ha hp _ (sites_inj (n+2)) S).trans_le
    (measureReal_mono ?_)
  intro N hN
  refine ⟨?_, ?_, ?_⟩
  · simpa [sites,S] using hN 0
  · simpa [sites,S,u] using hN u
  · intro j hj hk
    let i : Fin (n+2) := ⟨j.toNat, by omega⟩
    have hi : i ∉ S := by
      simp only [S, Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff, Fin.val_zero, i,u]
      omega
    rw [show j = sites (n+2) i by simp [sites,i, Int.toNat_of_nonneg hj.le],
      hN i, ite_eq_right hi]

theorem b_pos (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) (n : ℕ) :
    0 < b P n := by
  have h := p_pos ha hp n
  rw [p_eq hp] at h
  exact lt_of_le_of_lt (show 0 ≤ b P (n+1) from measureReal_nonneg) (sub_pos.mp h)

theorem b_zero (hp : Sampled a P) : b P 0 = a := by
  rw [b_eq hp, vac_zero hp, zero_add, vac_one hp]
  ring

theorem telescope {f g : ℕ → ℝ} (hf : Summable f) (hg : ∀ n, g n = f n - f (n+1)) :
    HasSum g (f 0) := by
  have ht := (summable_nat_add_iff 1).mpr hf
  rw [funext hg, ← sub_eq_of_eq_add hf.tsum_eq_zero_add]
  exact hf.hasSum.sub ht.hasSum

theorem b_mass (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) :
    HasSum (b P) 1 := by
  rw [← vac_zero hp]
  exact telescope (f := V P) (vac_summable ha hp) (b_eq hp)

theorem p_mass (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) :
    HasSum (p P) a := by
  rw [← b_zero hp]
  exact telescope (b_mass ha hp).summable (p_eq hp)

def select (q : ℕ → Prop) [DecidablePred q] (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if q n then f n else 0

theorem select_sum (q : ℕ → Prop) [DecidablePred q] {f : ℕ → ℝ} (hf : Summable f) :
    Summable (select q f) := by
  convert hf.indicator {i | q i} using 1
  ext i
  by_cases hi : q i <;> simp [select,Set.indicator,hi]

theorem parity_split {f : ℕ → ℝ} (hf : Summable f) :
    ∑' n, f n = (∑' n, select (fun j => ¬ Odd j) f n) + (∑' n, select Odd f n) := by
  rw [← (select_sum _ hf).tsum_add (select_sum _ hf)]
  apply tsum_congr
  intro n
  by_cases hn : Odd n <;> simp [select, hn]

theorem odd_shift {f : ℕ → ℝ} (hf : Summable f) :
    (∑' n, select Odd f n) = ∑' n, select (fun j => ¬ Odd j) (fun k => f (k+1)) n := by
  rw [(select_sum Odd hf).tsum_eq_zero_add]
  simp [select, Nat.odd_add_one]

end Mimics.Gaps

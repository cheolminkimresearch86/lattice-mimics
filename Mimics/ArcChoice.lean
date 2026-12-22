module

public import Mimics.ArcParity
public import Mimics.ArcCounts

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar


variable {M : ℕ} {T : Finset (Fin M)} {m : ℕ → ℕ}

/-- Unrestricted placement within each gap. Every interior site gets one
root. The excess over these roots totals one or zero according to parity. -/
structure FirstList (T : Finset (Fin M)) (m : ℕ → ℕ) : Prop where
  periodic : ∀ j, m (j+M) = m j
  zero : ∀ j, hit T j = true → m j = 0
  cover : ∀ j, hit T j = false → 1 ≤ m j
  count : ∀ a d, Gap T a d → tally m (a+1) (d-1) = d - d%2

/-- Number of excess roots seen since the preceding target. Its arbitrary
initial value will be discarded by reading one extra turn. -/
def used (T : Finset (Fin M)) (m : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun j u => if hit T j then 0 else u + (m j - 1))

theorem used_step (j : ℕ) : used T m (j+1) =
    if hit T j then 0 else used T m j + (m j - 1) := rfl

theorem previous {n : ℕ} (hx : ∃ i < n, hit T i = true) :
    ∃ a d, 0 < d ∧ n = a+d ∧ hit T a = true ∧
      ∀ k, 0 < k → k < d → hit T (a+k) = false := by
  induction n with
  | zero => simp at hx
  | succ n ih =>
    cases he : hit T n with
    | true => exact ⟨n,1,by omega,rfl,he,fun k hk hl => by omega⟩
    | false =>
      obtain ⟨i,hi,hh⟩ := hx
      have hn : i ≠ n := fun h => by rw [h,he] at hh; contradiction
      obtain ⟨a,d,hd,hg,ha,hk⟩ := ih ⟨i,by omega,hh⟩
      refine ⟨a,d+1,by omega,by omega,ha,?_⟩
      intro k hk' hl
      rcases eq_or_ne k d with rfl|hne
      · rwa [← hg]
      · exact hk k hk' (by omega)

theorem used_run (h : FirstList T m) {a : ℕ} (ha : hit T a = true) (n : ℕ)
    (hs : ∀ k, 0 < k → k ≤ n → hit T (a+k) = false) :
    used T m (a+1+n) + n = tally m (a+1) n := by
  induction n with
  | zero => simp [used_step,ha,tally]
  | succ n ih =>
    have hk : hit T (a+1+n) = false := by
      rw [show a+1+n = a+(n+1) by omega]
      exact hs _ (by omega) le_rfl
    have hl := h.cover _ hk
    specialize ih fun k h1 h2 => hs k h1 (by omega)
    rw [tally_end,← Nat.add_assoc (a+1) n 1,used_step,ite_eq_right (by simp [hk])]
    omega

theorem used_target (h : FirstList T m) (ht : T.Nonempty) {n : ℕ}
    (hn : M ≤ n) (hx : hit T n = true) : used T m n = extra T n := by
  obtain ⟨i,hi⟩ := ht
  obtain ⟨a,d,hd,rfl,ha,hk⟩ := previous (T := T) (n := n)
    ⟨i.val,by omega,(hit_fin T i).mpr hi⟩
  have hg : Gap T a d := ⟨hd,ha,hx,hk⟩
  have hu := used_run h ha (d-1) (fun k h1 h2 => hk k h1 (by omega))
  rw [h.count _ _ hg,show a+1+(d-1) = a+d by omega] at hu
  rw [(gap_mark T hg).2]
  omega

theorem ahead (ht : T.Nonempty) (a : ℕ) : ∃ k, hit T (a+k) = true := by
  obtain ⟨i,hi⟩ := ht
  have hh : hit T (i.val + a*M) = true := by
    induction a with
    | zero => simpa using (hit_fin T i).mpr hi
    | succ a ih => rw [Nat.succ_mul,← add_assoc,hit_period,ih]
  have ha : a ≤ a*M := Nat.le_mul_of_pos_right a (Nat.zero_lt_of_lt i.isLt)
  exact ⟨i.val + a*M - a,by rwa [Nat.add_sub_of_le (by omega : a ≤ i.val + a*M)]⟩

theorem used_le (h : FirstList T m) (ht : T.Nonempty) (n : ℕ) (hn : M ≤ n) :
    used T m n ≤ 1 := by
  obtain ⟨k,hk⟩ := ahead ht n
  induction k generalizing n with
  | zero =>
    rw [used_target h ht hn hk]
    exact extra_le _ _
  | succ k ih =>
    cases he : hit T n with
    | true =>
      rw [used_target h ht hn he]
      exact extra_le _ _
    | false =>
      specialize ih (n+1) (by omega) (by rwa [show n+1+k = n+k.succ by omega])
      rw [used_step,ite_eq_right (by simp [he])] at ih
      omega

end Mimics.Scalar

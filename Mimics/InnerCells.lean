module

public import Mimics.InnerError

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Work2.Model Filter Topology
open scoped ENNReal
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {ν : Measure ℝ} {J : Measure Joint}
open Pattern
variable {N n m D K j l k : ℕ} {S : Finset ℤ} {H ρ c C : ℝ}

open Scalar
variable {L i r : ℕ} {U : Finset (Fin (L+1))}

theorem signal_range (S : Finset ℤ) (hj : j < Cuts.len n) :
    signal n S j ∈ Set.Icc (0:ℝ) 1 := by
  rw [signal,Cuts.A,zero_add,zero_add,show Cuts.len n-j=Cuts.len n-(j+1)+1 by omega]
  change Cuts.start _ _ _ ∈ _
  simp only [Cuts.start_at,Parity.edge,Set.mem_Icc]
  split_ifs <;> norm_num
  split
  · split_ifs <;> omega
  · omega

theorem surplus_bound (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (n K : ℕ) (S : Finset ℤ) (j : ℕ) :
    |surplus N n K ρ S j| ≤ 2 := by
  have hx : (inner (augmented n K S) j:ℝ) ≤ 2 := by exact_mod_cast inner_cap _ _
  unfold surplus
  rw [abs_le];constructor <;> linarith [hm.1,hm.2,Nat.cast_nonneg (α:=ℝ) (inner (augmented n K S) j)]

theorem residual_bound (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (n K : ℕ) (S : Finset ℤ) (j : ℕ) :
    |residual N n K ρ S j| ≤ 3 := by
  apply (abs_sub _ _).trans
  apply le_trans (add_le_add_left (surplus_bound hm n K S j) _)
  have hh : |extend n K (fun i => signal n S i - ρ) j| ≤ 1 := by
    unfold extend
    split
    · rename_i h
      obtain ⟨h1,h2⟩ := signal_range (n:=n) (j:=j-K) S (by omega)
      rw [abs_le];constructor <;> linarith [hρ.1,hρ.2]
    · norm_num
  linarith

theorem global_prefix {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 3)
    (hc : ∀ r ≤ D, |∑ j ∈ range r, f (K+j)| ≤ 8) (hj : j ≤ K+D+K) :
    |∑ i ∈ range j, f i| ≤ 8+6*(K:ℝ) := by
  have he (s t : ℕ) (ht : t ≤ K) : |∑ i ∈ range t, f (s+i)| ≤ 3*(K:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun _ _ => hf _).trans
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
    gcongr
  have h0 (t : ℕ) (ht : t ≤ K) : |∑ i ∈ range t, f i| ≤ 3*(K:ℝ) := by
    simpa only [zero_add] using he 0 t ht
  by_cases h : j ≤ K
  · linarith [h0 _ h,Nat.cast_nonneg (α:=ℝ) K]
  let r := min (j-K) D
  let t := j - (K+r)
  have eq : j = (K+r)+t := by unfold t r;omega
  have ht : t ≤ K := by unfold t r;omega
  rw [eq,sum_range_add,sum_range_add]
  refine (abs_add_le _ _).trans ?_
  apply le_trans (add_le_add (abs_add_le _ _) (he _ _ ht))
  linarith [h0 K le_rfl,hc r (min_le_right _ _)]

theorem residual_prefix (hs : S ⊆ win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    (hN : 1 ≤ N) (hn : n ≤ 2*N) (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hj : j ≤ Cuts.len (n+K)) :
    |∑ i ∈ range j, residual N n K ρ S i| ≤ 8+6*(K:ℝ) :=
  global_prefix (residual_bound hm hρ _ _ _) (fun _ => core_prefix hs ht hk hN hn)
    (by unfold Cuts.len at *;omega)

theorem discrete_split {b e : ℕ → ℝ} (hd : ∀ j, j < Cuts.len n → signal n S j - ρ = b j + e j)
    (N K i : ℕ) :
    surplus N n K ρ S i = extend n K b i + extend n K e i + residual N n K ρ S i := by
  unfold residual extend
  split
  · rename_i hi;dsimp only;rw [hd (i-K) (by omega)];ring
  · ring

theorem component_caps {b e : ℕ → ℝ} (h : Cuts.Large N n H) (hc : 0 < C)
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ j, j < Cuts.len n → signal n S j - ρ = b j + e j)
    (hb : ∀ j, j < Cuts.len n → 0 ≤ b j ∧ b j ≤ C*Cuts.profile N n H j) (i K : ℕ) :
    |extend n K b i| ≤ 2*C ∧ |extend n K e i| ≤ 1+2*C := by
  unfold extend
  split
  · rename_i hi
    have hh : i-K < Cuts.len n := by omega
    have h1 := (hb _ hh).1
    have h2 := (hb _ hh).2.trans (mul_le_mul_of_nonneg_left (Cuts.profile_bounds h (i-K)).2 hc.le)
    obtain ⟨hx,hy⟩ := signal_range S hh
    rw [abs_of_nonneg h1,abs_le]
    exact ⟨by linarith,by constructor <;> linarith [hρ.1,hρ.2,hd _ hh]⟩
  · rw [abs_zero];constructor <;> linarith

end Mimics.Endpoint

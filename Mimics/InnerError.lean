module

public import Mimics.InnerParity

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

theorem inner_arc (he : Scalar.hit U L = true) (hl : 2 ≤ lead U) (i r : ℕ) :
    |(∑ j ∈ range r, (1-(inner U (i+j):ℝ))) - Quad.edges U i r| ≤ 2 := by
  have h := inner_tally he hl i r
  have hp := extra_le U (lead U)
  have hh := (lemma_4_3 U i r).1
  simp only [Quad.edges,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,abs_le] at hh ⊢
  have ht : |(r:ℤ)-(tally (inner U) i r:ℤ)-Parity.line (arc U i r)| ≤ 2 := by
    simp only [←Nat.cast_sum] at hh
    unfold Scalar.tally at h ⊢
    rw [abs_le];split_ifs at h <;> omega
  rw [abs_le] at ht
  simp only [Scalar.tally] at ht
  exact_mod_cast ht

theorem signal_prefix (n : ℕ) (S : Finset ℤ) (hr : r ≤ Cuts.len n) :
    (∑ j ∈ range r, signal n S j) - Quad.edges (strip n (Cuts.len n) S) 0 r ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hp : 0 < r
  · have h := Cuts.A_interval (strip n (Cuts.len n) S) 0 hp hr
    rw [Cuts.dot_box _ hr, Nat.Ico_zero_eq_range, Nat.zero_add, Nat.sub_zero] at h
    exact h
  · have : r = 0 := by omega
    simp [this,Quad.edges,arc_nil,Parity.line,Parity.steps_nil,Parity.edge,Set.mem_Icc]

theorem root_prefix (hs : S ⊆ win n) (ht : S.Nonempty) (hK : 2 ≤ K)
    (hr : r ≤ Cuts.len n) :
    |∑ j ∈ range r, (1-(inner (augmented n K S) (K+j):ℝ)-signal n S j)| ≤ 3 := by
  have h := inner_arc (end_hit n K S) (hK.trans (lead_bounds hs ht).1) K r
  have he : Quad.edges (augmented n K S) K r = Quad.edges (strip n (Cuts.len n) S) 0 r := by
    apply Cuts.edges_match (Nat.succ_pos _) (by unfold Cuts.len;omega)
    intro j hj;rw [zero_add];exact same_core _ _ _ (hj.trans_le hr)
  rw [he,abs_le] at h
  obtain ⟨h1,h2⟩ := signal_prefix n S hr
  rw [sum_sub_distrib,abs_le];constructor <;> linarith

def density (N : ℕ) (ρ : ℝ) := 1 - ρ - 1/(N:ℝ)

theorem density_eventually (hρ : ρ < 1) :
    ∀ᶠ N in atTop, (1-ρ)/2 ≤ density N ρ := by
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (show (0:ℝ) < (1-ρ)/2 by linarith))] with N h
  unfold density;linarith

def extend (n K : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  if K ≤ i ∧ i < K+Cuts.len n then f (i-K) else 0

def surplus (N n K : ℕ) (ρ : ℝ) (S : Finset ℤ) (j : ℕ) :=
  density N ρ - inner (augmented n K S) j

def residual (N n K : ℕ) (ρ : ℝ) (S : Finset ℤ) (j : ℕ) :=
  surplus N n K ρ S j - extend n K (fun i => signal n S i - ρ) j

theorem core_residual (hj : j < Cuts.len n) :
    residual N n K ρ S (K+j) =
    1-(inner (augmented n K S) (K+j):ℝ)-signal n S j-1/N := by
  rw [residual,surplus,density,extend,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  ring

theorem core_prefix (hs : S ⊆ win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    (hN : 1 ≤ N) (hn : n ≤ 2*N) (hr : r ≤ Cuts.len n) :
    |∑ j ∈ range r, residual N n K ρ S (K+j)| ≤ 8 := by
  have hh : (r:ℝ)/N ≤ 5 := (div_le_iff₀ (by positivity)).mpr (by
    exact_mod_cast (show r ≤ 5*N by unfold Cuts.len at hr;omega))
  have hx := root_prefix hs ht hk hr
  rw [sum_congr rfl (fun j hj => core_residual ((mem_range.mp hj).trans_le hr)),
    sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one_div]
  rw [abs_le] at hx ⊢
  constructor <;> linarith [show 0 ≤ (r:ℝ)/N by positivity]

end Mimics.Endpoint

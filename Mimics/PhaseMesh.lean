module

public import Mimics.Frame
public import Mimics.Mesh

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Config} {r : ℕ} {a B : ℝ}
variable {θ : Ω → ℝ}

def cutoff (θ : Ω → ℝ) (n k : ℕ) := {ω | k < bin n (θ ω)}

theorem cutoff_meas (hm : Measurable θ) (n k : ℕ) : MeasurableSet (cutoff θ n k) :=
  measurableSet_lt measurable_const (hm.mul measurable_const).nat_floor

def jump (a : ℝ) (X : Ω → Config) (θ : Ω → ℝ) (F : SchwartzMap (Coordinates r) ℂ)
    (t : ℝ) (n k : ℕ) (ω : Ω) :=
  mask (cutoff θ n k) ω * centered (delta F (node a n (k+1)) (node a n k)) t (X ω)

def path (a : ℝ) (X : Ω → Config) (θ : Ω → ℝ) (F : SchwartzMap (Coordinates r) ℂ)
    (t : ℝ) (n : ℕ) (ω : Ω) := ∑ k ∈ range n, jump a X θ F t n k ω

omit [MeasurableSpace Ω] in
theorem path_eq (a : ℝ) {ω : Ω} (hx : Ready (X ω)) (hz : θ ω ∈ Set.Ico (0:ℝ) 1)
    (F : SchwartzMap (Coordinates r) ℂ) (t : ℝ) (n : ℕ) :
    path a X θ F t n ω = stat F (t + node a n (bin n (θ ω))) (X ω) - stat F t (X ω) := by
  rw [path,← sum_subset (range_mono (bin_le hz n)) (by
    intro k _ hk
    have he : ω ∉ cutoff θ n k := fun hh => hk (mem_range.mpr hh)
    rw [jump,mask,Set.indicator_of_notMem he,zero_mul])]
  have he := sum_range_sub (fun k => stat F (t + node a n k) (X ω)) (bin n (θ ω))
  rw [show node a n 0 = 0 by simp [node],add_zero] at he
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro k hk
  have h : ω ∈ cutoff θ n k := mem_range.mp hk
  rw [jump,mask,Set.indicator_of_mem h,one_mul,centered,delta_mean,sub_zero,stat_inc hx]

theorem Frame.jump_int (d : Frame B r P X) (a : ℝ) (hm : Measurable θ)
    (F : SchwartzMap (Coordinates r) ℂ) (t : ℝ) (n k : ℕ) :
    Integrable (jump a X θ F t n k) P := by
  let _ := d.prob
  exact (mask_L2 (P := P) (cutoff_meas hm n k)).1.integrable_mul
    ((centered_L2 d.band d.order d.one d.two _ _).comp_measurePreserving d.mp)

theorem Frame.path_bound (d : Frame B r P X) (ha : 0 < a) (hm : Measurable θ)
    (g : Envelope B 1) {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F)
    (s : ℝ) (I : Finset ℤ) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ I, ‖∫ ω, path a X θ F (loc a s i) n ω ∂P‖^2 ≤
    prefactor a g r * speed F a ^ 2 * a^2 := by
  have he (i) : (∫ ω, path a X θ F (loc a s i) n ω ∂P) =
      ∑ k ∈ range n, ∫ ω, jump a X θ F (loc a s i) n k ω ∂P :=
    integral_finsetSum _ (fun k _ => d.jump_int a hm F _ n k)
  simp_rw [he]
  apply mesh_L2 (a := a) hn I (fun k i => ∫ ω, jump a X θ F (loc a s i) n k ω ∂P)
  intro k hk
  have hk' := mem_range.mp hk
  refine (d.mask_sum ha g (delta_box hf (node a n (k+1)) (node a n k)) s
    (cutoff_meas hm n k) I).trans ?_
  simpa only [node_step ha] using bessel_speed F g (node_bound ha (Nat.succ_le_of_lt hk'))
    (node_bound ha hk'.le)

end Mimics.Alignment

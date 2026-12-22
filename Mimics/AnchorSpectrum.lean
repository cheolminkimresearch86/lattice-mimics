module

public import Mimics.Sample

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open Sampling
variable {r : ℕ} {ι : Type} {f g : Sites r → ℝ} {s t u : Set (Coordinates r)}

def vanishes (s : Set (Coordinates r)) (H : Sites r → ℂ) :=
  ∀ ξ ∈ s, (∑' z, H z * osc (vec z) ξ) = 0

def carried (s : Set (Coordinates r)) (f : Sites r → ℝ) :=
  ∀ H : Sites r → ℂ, Summable H → Summable (fun z => H z * (f z:ℂ)) ∧
    (vanishes s H → (∑' z, H z * (f z:ℂ)) = 0)

theorem carrier_mono (hf : carried s f) (hs : s ⊆ t) : carried t f := by
  intro H h
  exact ⟨(hf H h).1,fun hz => (hf H h).2 fun ξ hξ => hz ξ (hs hξ)⟩

theorem carrier_const (c : ℝ) (hs : 0 ∈ s) : carried s (fun _ => c) := by
  intro H h
  refine ⟨h.mul_right _,fun hz => ?_⟩
  have he := hz 0 hs
  simp [osc] at he
  rw [tsum_mul_right,he,zero_mul]

theorem carrier_scale (hf : carried s f) (c : ℝ) : carried s (fun z => c * f z) := by
  intro H h
  have he (z) : H z * ((c * f z:ℝ):ℂ) = H z * (f z:ℂ) * c := by push_cast; ring
  simp_rw [he]
  exact ⟨(hf H h).1.mul_right _,fun hz => by rw [tsum_mul_right,(hf H h).2 hz,zero_mul]⟩

theorem carrier_sum (I : Finset ι) (w : ι → Sites r → ℝ)
    (hw : ∀ i ∈ I, carried s (w i)) : carried s (fun z => ∑ i ∈ I, w i z) := by
  intro H h
  simp only [Complex.ofReal_sum,mul_sum]
  have ht (i) (hi : i ∈ I) := (hw i hi H h).1
  refine ⟨summable_sum ht,fun hz => ?_⟩
  rw [Summable.tsum_finsetSum ht]
  exact sum_eq_zero fun i hi => (hw i hi H h).2 hz

theorem osc_mul (x ξ η : Coordinates r) : osc x (ξ+η) = osc x ξ * osc x η := by
  unfold osc
  rw [←Complex.exp_add]
  simp only [Pi.add_apply,mul_add,sum_add_distrib]
  push_cast
  ring_nf

theorem carrier_mul (hf : carried s f) (hg : carried t g)
    (hu : ∀ ξ ∈ s, ∀ η ∈ t, ξ+η ∈ u) : carried u (fun z => f z * g z) := by
  intro H h
  simp only [Complex.ofReal_mul,←mul_assoc]
  refine ⟨(hg _ (hf H h).1).1,fun hz => (hg _ (hf H h).1).2 ?_⟩
  intro η hη
  have ht : Summable (fun z => H z * osc (vec z) η) := by
    apply Summable.of_norm
    simp only [norm_mul,osc_norm,mul_one]
    exact h.norm
  have hv : vanishes s (fun z => H z * osc (vec z) η) := by
    intro ξ hξ
    simp only [mul_assoc,←osc_mul,add_comm η]
    exact hz _ (hu ξ hξ η hη)
  simpa only [mul_right_comm (H _) (osc _ η)] using (hf _ ht).2 hv

theorem carrier_prod (I : Finset ι) (w : ι → Sites r → ℝ) (S : ι → Set (Coordinates r))
    (hw : ∀ i ∈ I, carried (S i) (w i))
    (hu : ∀ v : ι → Coordinates r, (∀ i ∈ I, v i ∈ S i) → (∑ i ∈ I, v i) ∈ u) :
    carried u (fun z => ∏ i ∈ I, w i z) := by
  classical
  induction I using Finset.induction_on generalizing u with
  | empty =>
    simp only [prod_empty]
    exact carrier_const 1 (by simpa using hu 0 (by simp))
  | @insert j I hj ih =>
    let T := {ξ | ∃ v : ι → Coordinates r, (∀ i ∈ I, v i ∈ S i) ∧ ξ = ∑ i ∈ I, v i}
    have ht : carried T (fun z => ∏ i ∈ I, w i z) :=
      ih (fun i hi => hw _ (mem_insert_of_mem hi)) (fun v hv => ⟨v,hv,rfl⟩)
    simp only [prod_insert hj]
    apply carrier_mul (hw j (mem_insert_self _ _)) ht
    rintro ξ hξ _ ⟨v,hv,rfl⟩
    have he := hu (Function.update v j ξ) (by
      intro i hi
      rcases mem_insert.mp hi with rfl|hh
      · simpa using hξ
      · simpa [ne_of_mem_of_not_mem hh hj] using hv i hh)
    rw [sum_insert hj,Function.update_self,
      sum_congr rfl (g:=v) (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hj) _ _)] at he
    exact he

end Mimics.Coupling

module

public import Mimics.TwinWords
public import Mimics.SupplyBound

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle Quad Cover
open scoped Classical
variable {M L q : ℕ} {η : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (hm : 0 < M) (hl : L ≤ M) (G : Blocks ι M)

include hl in
theorem twin_tail (u : Fin q → ℕ) (hq : 0 < q)
    (hi : Function.Injective (blocks hm u)) (hη : 0 < η)
    (he : 2*η ≤ E (prob M L) (hitTwin hm 0)) :
    Pr (prob M L) (fun U => totalHit hm u U < q*η) ≤ exp (-(q:ℝ)*η^2/522)*2 := by
  have hv : (∑ k, extendCost (blocks hm u) (fun _ => 1) k ^ 2) = q*(261:ℝ) := by
    rw [cost_sum hi];simp
  have ht := cycle_tail hm hl (twin_osc hm u hi) (by rw [hv];positivity)
    (show 0 < (q:ℝ)*η by positivity)
  rw [← pr_eq,hv,show -(((q:ℝ)*η)^2)/(2*(q*261)) = -(q:ℝ)*η^2/522 by field_simp;ring,
    mul_comm 2 (exp _)] at ht
  refine (monoPr (prob_law hm hl) ?_).trans ht
  intro T hT
  have heq : E (prob M L) (totalHit hm u) = q * E (prob M L) (hitTwin hm 0) := by
    unfold totalHit;rw [sumE _ univ (fun i => hitTwin hm (u i))]
    simp_rw [twin_mean hm hl (u _)]
    simp
  change _ < |totalHit _ _ _ - E _ _|
  rw [heq,lt_abs]
  right; nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg q)]

omit [Fintype ι] [DecidableEq ι] in
theorem twin_eligible (T : Finset (Fin M)) {i j : ι} (hj : G.pos j = G.pos i + 256)
    (hh : slab hm (G.pos i) 261 T = twin) :
    Eligible G T i ∧ left G i ∈ T ∧ Eligible G T j ∧ left G j ∉ T := by
  have ha (k : Fin 261) : Scalar.hit T (G.pos i + k.val) = decide (k ∈ twin) := by
    rw [slab_hit hm T (G.pos i) 261 k,hh]
  have hb (k : ℕ) (hk : k < 5) : atB G i k ∈ T ↔ (⟨k,by omega⟩ : Fin 261) ∈ twin := by
    rw [← Scalar.hit_fin,show (atB G i k).val = G.pos i+k from
      congrArg (_+·) (Nat.mod_eq_of_lt hk),ha ⟨k,by omega⟩,decide_eq_true_eq]
  have hc (k : ℕ) (hk : k < 5) : atB G j k ∈ T ↔ (⟨256+k,by omega⟩ : Fin 261) ∈ twin := by
    have hv : (atB G j k).val = G.pos i+(256+k) := by
      simp [atB,hj,Nat.mod_eq_of_lt hk,add_assoc]
    rw [← Scalar.hit_fin,hv,ha ⟨256+k,by omega⟩,decide_eq_true_eq]
  simp only [Eligible,left,right,hb 0 (by decide),hb 1 (by decide),hb 2 (by decide),hb 3 (by decide),hb 4 (by decide),hc 0 (by decide),hc 1 (by decide),hc 2 (by decide),hc 3 (by decide),hc 4 (by decide)]
  norm_num [twin,Fin.ext_iff]

omit [Fintype ι] in
theorem twin_mix (T : Finset (Fin M)) (f : Fin q → ι) (hf : Function.Injective f)
    (j : ι → ι) (hj : ∀ i ∈ univ.image f, G.pos (j i) = G.pos i + 256) :
    totalHit hm (G.pos ∘ f) T ≤ countMix G (univ.image f) j T := by
  unfold totalHit countMix mixedSet
  rw [← sum_boole, sum_image hf.injOn]
  refine sum_le_sum fun k _ => ?_
  simp only [Function.comp_apply,hitTwin,ind]
  split
  next h =>
    obtain ⟨ha,hb,hc,hd⟩ := twin_eligible hm G T (hj _ (mem_image_of_mem f (mem_univ k))) h
    simp [cold_canon,show Eligible G (cold G T) (f k) by rw [cold,eligible_turn];exact ha,
      show Eligible G (cold G T) (j (f k)) by rw [cold,eligible_turn];exact hc,orient,ha,hb,hd]
  next => split <;> norm_num

end Mimics.Cuts

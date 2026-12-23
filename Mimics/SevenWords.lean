module

public import Mimics.SevenCycle
public import Mimics.FreeCenters

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle Quad Cover Filter Topology MeasureTheory Binary
open scoped Classical
def twin : Finset (Fin 7) := {0,2,4,6}
def hitTwin {M : ℕ} (hm : 0 < M) (a : ℕ) (T : Finset (Fin M)) :=
  ind (slab hm a 7 T = twin)
variable {M L q : ℕ} {a : ℝ} {P : Measure Counts}
theorem twin_mean (hm : 0 < M) (hl : L ≤ M) (u : ℕ) :
    E (prob M L) (hitTwin hm u) = E (prob M L) (hitTwin hm 0) := by
  let f := fun U => ind (U=twin)
  have h := (avg_slab hm hl (le_refl L) u f).trans (avg_slab hm hl (le_refl L) 0 f).symm
  unfold Quad.avg at h
  rw [full_rank hm hl] at h; exact h

theorem twin_pos (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ m in atTop,
      2*η ≤ E (prob (period m) (modes a m)) (hitTwin (period_pos m) 0) := by
  have ht := average_limit ha hp (Gaps.sites 7) (fun T => ind (T=twin))
  let v := localLaw P (Gaps.sites 7) twin
  have hv : 0 < v := by
    let _ := hp.1
    refine (counts_full_support ha hp (Gaps.sites 7) (Gaps.sites_inj 7) twin).trans_le
      (measureReal_mono ?_)
    intro N hN
    change observe _ N = _
    ext i
    simp only [observe,readBits,mem_filter,mem_univ,true_and,decode,decide_eq_true_eq,hN i]
    split <;> simp_all only [Nat.zero_ne_one,iff_self]
  have he : (∑ T, localLaw P (Gaps.sites 7) T * ind (T=twin)) = v := by
    rw [sum_eq_single twin]
    · simp [v,ind]
    · intro T _ hn;simp [ind,hn]
    · simp
  have hu (m) : residue (period_pos m) ∘ Gaps.sites 7 = seg (period_pos m) 0 7 := by
    funext i; simp [Gaps.sites,seg]
  simp_rw [he,hu] at ht
  refine ⟨v/4,by positivity,?_⟩
  filter_upwards [ht.eventually (Ioi_mem_nhds (show 2*(v/4) < v by linarith))] with m hm
  exact le_of_lt hm

variable (hm : 0 < M) (u : Fin q → ℕ)
def totalHit (T : Finset (Fin M)) := ∑ i, hitTwin hm (u i) T
def blocks (i : Fin q × Fin 7) := seg hm (u i.1) 7 i.2
theorem block_inj (hr : ∀ i, u i + 6 < M)
    (hu : ∀ i j, i ≠ j → u i + 6 < u j ∨ u j + 6 < u i) :
    Function.Injective (blocks hm u) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  change residue hm ((k.val:ℤ)+u i) = residue hm ((l.val:ℤ)+u j) at h
  have hi := hr i;have hj := hr j
  have he := residue_inj hm (by exact_mod_cast
    (show |((k.val:ℤ)+u i) - ((l.val:ℤ)+u j)| < (M:ℤ) by rw [abs_lt];omega)) h
  have hij : i=j := by by_contra hn;have := hu i j hn;omega
  subst j
  simp only [Prod.mk.injEq,true_and,Fin.ext_iff];omega

theorem twin_osc (h : Function.Injective (blocks hm u)) :
    Osc (extendCost (blocks hm u) (fun _ => 1)) (totalHit hm u) := by
  intro T k hk
  unfold totalHit
  rw [← sum_sub_distrib]
  have hz (i) (hn : ∀ j, blocks hm u (i,j) ≠ k) :
      hitTwin hm (u i) (insert k T) - hitTwin hm (u i) T = 0 := by
    have hs : slab hm (u i) 7 (insert k T) = slab hm (u i) 7 T := by
      ext j; simp [slab,restrictBits,show seg hm (u i) 7 j ≠ k from hn j]
    rw [hitTwin,hs,hitTwin,sub_self]
  by_cases hh : k ∈ Set.range (blocks hm u)
  · obtain ⟨⟨i,j⟩,rfl⟩ := hh
    rw [cost_at h,sum_eq_single i]
    · unfold hitTwin
      rw [abs_le];constructor <;> linarith [ind_nn (slab hm (u i) 7 (insert (blocks hm u (i,j)) T)=twin),
        ind_le (slab hm (u i) 7 (insert (blocks hm u (i,j)) T)=twin),ind_nn (slab hm (u i) 7 T=twin),
        ind_le (slab hm (u i) 7 T=twin)]
    · exact fun i' _ hi => hz _ fun j' e => hi (congrArg Prod.fst (h e))
    · simp
  · rw [cost_off _ _ _ hh,sum_eq_zero (fun i _ => hz i fun j e => hh ⟨_,e⟩),abs_zero]


open Mimics.Cycle Quad Cover
open scoped Classical
variable {η : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (hl : L ≤ M) (G : Blocks ι M)

include hl in
theorem twin_tail (u : Fin q → ℕ) (hq : 0 < q)
    (hi : Function.Injective (blocks hm u)) (hη : 0 < η)
    (he : 2*η ≤ E (prob M L) (hitTwin hm 0)) :
    Pr (prob M L) (fun U => totalHit hm u U < q*η) ≤ exp (-(q:ℝ)*η^2/14)*2 := by
  have hv : (∑ k, extendCost (blocks hm u) (fun _ => 1) k ^ 2) = q*(7:ℝ) := by
    rw [cost_sum hi];simp
  have ht := cycle_tail hm hl (twin_osc hm u hi) (by rw [hv];positivity)
    (show 0 < (q:ℝ)*η by positivity)
  rw [← pr_eq,hv,show -(((q:ℝ)*η)^2)/(2*(q*7)) = -(q:ℝ)*η^2/14 by field_simp;ring,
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
theorem twin_eligible (T : Finset (Fin M)) (i : ι)
    (hh : slab hm (G.pos i) 7 T = twin) : Eligible G T i := by
  have ha (k : Fin 7) : Scalar.hit T (G.pos i + k.val) = decide (k ∈ twin) := by
    rw [slab_hit hm T (G.pos i) 7 k,hh]
  have hb (k : ℕ) (hk : k < 7) : atB G i k ∈ T ↔ (⟨k,by omega⟩ : Fin 7) ∈ twin := by
    rw [← Scalar.hit_fin,show (atB G i k).val = G.pos i+k from
      congrArg (_+·) (Nat.mod_eq_of_lt hk),ha ⟨k,by omega⟩,decide_eq_true_eq]
  simp only [Eligible,left,right,hb 0 (by decide),hb 1 (by decide),hb 2 (by decide),hb 3 (by decide),hb 4 (by decide),hb 5 (by decide),hb 6 (by decide)]
  decide
end Mimics.Seven

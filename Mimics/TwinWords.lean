module

public import Mimics.FreeCharge
public import Mimics.BlockLimit

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle Quad Cover Filter Topology MeasureTheory Binary
open scoped Classical
def twin : Finset (Fin 261) := {0,1,4,256,258,260}
def hitTwin {M : ℕ} (hm : 0 < M) (a : ℕ) (T : Finset (Fin M)) :=
  ind (slab hm a 261 T = twin)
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
  have ht := average_limit ha hp (Gaps.sites 261) (fun T => ind (T=twin))
  let v := localLaw P (Gaps.sites 261) twin
  have hv : 0 < v := by
    let _ := hp.1
    refine (counts_full_support ha hp (Gaps.sites 261) (Gaps.sites_inj 261) twin).trans_le
      (measureReal_mono ?_)
    intro N hN
    change observe _ N = _
    ext i
    simp only [observe,readBits,mem_filter,mem_univ,true_and,decode,decide_eq_true_eq,hN i]
    split <;> simp_all only [Nat.zero_ne_one,iff_self]
  have he : (∑ T, localLaw P (Gaps.sites 261) T * ind (T=twin)) = v := by
    rw [sum_eq_single twin]
    · simp [v,ind]
    · intro T _ hn;simp [ind,hn]
    · simp
  have hu (m) : residue (period_pos m) ∘ Gaps.sites 261 = seg (period_pos m) 0 261 := by
    funext i; simp [Gaps.sites,seg]
  simp_rw [he,hu] at ht
  refine ⟨v/4,by positivity,?_⟩
  filter_upwards [ht.eventually (Ioi_mem_nhds (show 2*(v/4) < v by linarith))] with m hm
  exact le_of_lt hm

variable (hm : 0 < M) (u : Fin q → ℕ)
def totalHit (T : Finset (Fin M)) := ∑ i, hitTwin hm (u i) T
def blocks (i : Fin q × Fin 261) := seg hm (u i.1) 261 i.2
theorem block_inj (hr : ∀ i, u i + 260 < M)
    (hu : ∀ i j, i ≠ j → u i + 260 < u j ∨ u j + 260 < u i) :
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
    have hs : slab hm (u i) 261 (insert k T) = slab hm (u i) 261 T := by
      ext j; simp [slab,restrictBits,show seg hm (u i) 261 j ≠ k from hn j]
    rw [hitTwin,hs,hitTwin,sub_self]
  by_cases hh : k ∈ Set.range (blocks hm u)
  · obtain ⟨⟨i,j⟩,rfl⟩ := hh
    rw [cost_at h,sum_eq_single i]
    · unfold hitTwin
      rw [abs_le];constructor <;> linarith [ind_nn (slab hm (u i) 261 (insert (blocks hm u (i,j)) T)=twin),
        ind_le (slab hm (u i) 261 (insert (blocks hm u (i,j)) T)=twin),ind_nn (slab hm (u i) 261 T=twin),
        ind_le (slab hm (u i) 261 T=twin)]
    · exact fun i' _ hi => hz _ fun j' e => hi (congrArg Prod.fst (h e))
    · simp
  · rw [cost_off _ _ _ hh,sum_eq_zero (fun i _ => hz i fun j e => hh ⟨_,e⟩),abs_zero]

end Mimics.Cuts

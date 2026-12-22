module

public import Mimics.RareBits

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} (G : Blocks ι M)
def usable (d p : ℝ) := d ≤ p ∧ d ≤ 1-p
def floorP (d : ℝ) := d/(1+exp 1032)
theorem floor_pos {d : ℝ} (hd : 0 < d) : 0 < floorP d := by unfold floorP;positivity

omit [Fintype ι] [DecidableEq ι] in
theorem charge_word (h : Sparse G) (T : Finset (Fin M)) (hc : Canon G T)
    {i j : ι} (hi : Eligible G T i) (hj : Eligible G T j)
    (hn : G.pos j = G.pos i + 256) (y : Bonds ι) (hf : ¬ incident y i)
    {d : ℝ} (hd : 0 < d) (h1 : ¬ Rare (mobile (fugacity G T) y i) d true)
    (h2 : ¬ Rare (mobile (fugacity G T) y j) d false) :
    usable (floorP d) (mobile (fugacity G T) y i) := by
  simp only [Rare,coin,Bool.false_eq_true,↓reduceIte,not_lt] at h1 h2
  refine ⟨(show floorP d ≤ d from (div_le_iff₀ (by positivity)).mpr
    (by nlinarith [mul_pos hd (exp_pos 1032)])).trans h1,?_⟩
  have hj' : ¬incident y j := by
    intro he;rw [mobile,ite_eq_left he] at h2;linarith
  rw [mobile,ite_eq_right hj',fugacity,ite_eq_left hj] at h2
  rw [mobile,ite_eq_right hf,fugacity,ite_eq_left hi,floorP]
  have hu : exp (force G T i) ≤ exp 1032 * exp (force G T j) := by
    rw [← exp_add,exp_le_exp];linarith [force_order G h T hc hi hj hn]
  have hv : d * (1+exp (force G T j)) ≤ 1 := by
    field_simp at h2;linarith
  have hw : d * (1+exp (force G T i)) ≤ 1+exp 1032 := by
    nlinarith only [mul_le_mul_of_nonneg_left hu hd.le,
      mul_le_mul_of_nonneg_left hv (exp_pos 1032).le,
      show d ≤ 1 by nlinarith [exp_pos (force G T j)], mul_pos hd (exp_pos 1032)]
  field_simp;linarith

theorem count_incident (S : Finset ι) (y : Bonds ι) :
    ∑ i ∈ S, ind (incident y i) ≤ 2 * fee S y := by
  let g := fun i (e : Edges ι) =>
    if y e = true then ind (i=e.1) + ind (i=e.2) else 0
  have hn (i e) : 0 ≤ g i e := by
    unfold g;split;exact add_nonneg (ind_nn _) (ind_nn _);exact le_rfl
  have hh (k : ι) : (∑ i ∈ S, ind (i=k)) = ind (k ∈ S) := by
    have he (i : ι) : ind (i=k) = if i=k then 1 else 0 := by unfold ind;split <;> simp_all only
    simp_rw [he]
    by_cases hk : k ∈ S <;> simp [hk,ind]
  calc
    _ ≤ ∑ i ∈ S, ∑ e, g i e := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : incident y i
      · obtain ⟨e,he,hk⟩ := h
        refine le_trans ?_ (single_le_sum (fun j _ => hn i j) (mem_univ e))
        apply (ind_le _).trans
        unfold g;rw [ite_eq_left he]
        rcases hk with rfl|rfl <;> simp [ind] <;> split <;> norm_num
      · simp [ind,h]; exact sum_nonneg fun e _ => hn i e
    _ ≤ _ := by
      rw [sum_comm,fee,mul_sum]
      refine sum_le_sum fun e _ => ?_
      cases he : y e
      · simp [g,he,bit]
      · simp only [g,he,↓reduceIte,bit,sum_add_distrib,hh]
        unfold ind meets
        split_ifs <;> norm_num <;> tauto

def mixedSet (I : Finset ι) (j : ι → ι) (T : Finset (Fin M)) (x : ι → Bool) :=
  I.filter fun i => Canon G T ∧ Eligible G T i ∧ Eligible G T (j i) ∧ x i = true ∧ x (j i) = false
def supply (I : Finset ι) (d : ℝ) (p : ι → ℝ) :=
  ∑ i ∈ I, ind (usable d (p i))
theorem charge_sum (h : Sparse G) (I : Finset ι) (j : ι → ι)
    (hj : ∀ i ∈ I, G.pos (j i) = G.pos i + 256) (T : Finset (Fin M)) (x : ι → Bool)
    (y : Bonds ι) {d : ℝ} (hd : 0 < d) :
    let S := mixedSet G I j T x
    let p := mobile (fugacity G T) y
    (S.card:ℝ) ≤ 2*fee S y + supply I (floorP d) p +
      surprises I p d x + surprises (I.image j) p d x := by
  intro S p
  have hi : Set.InjOn j I := fun i a k b e => pos_one G
    (by have := hj i a; have h2 := hj k b;rw [e] at this;omega)
  have hs : S ⊆ I := filter_subset _ _
  rw [surprises,surprises,sum_image hi,supply]
  refine le_trans ?_ (add_le_add_left (add_le_add_left (add_le_add_left
    (count_incident S y) _) _) _)
  have he : (S.card:ℝ) = ∑ i ∈ S, (1:ℝ) := by simp
  rw [he,add_assoc,add_assoc,← sum_add_distrib,← sum_add_distrib]
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => add_nonneg (ind_nn _) (add_nonneg (ind_nn _) (ind_nn _)))))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hI => ?_
  obtain ⟨hI,hc,ha,hb,hx,hy⟩ := mem_filter.mp hI
  have ht := charge_word G h T hc ha hb (hj i hI) y (d:=d)
  rw [hx,hy]
  change 1 ≤ ind _ + (ind (usable _ (mobile (fugacity G T) y i)) +
    (ind (Rare (mobile (fugacity G T) y i) d true) + ind (Rare (mobile (fugacity G T) y (j i)) d false)))
  unfold ind
  split_ifs <;> norm_num; tauto

end Mimics.Cuts

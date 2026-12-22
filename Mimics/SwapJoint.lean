module

public import Mimics.Transport
public import Mimics.ConditionalMeans

@[expose] public section
noncomputable section
namespace Mimics.Transport
open Finset
open Mimics.Cover
variable {ι : Type} [DecidableEq ι] {s : Family ι} {w : Weight ι}
   {r : ℕ} {i : ι}

def conditional (w : Weight ι) (s : Family ι) (T : Finset ι) : ℝ :=
  if T ∈ s then w T / mass w s else 0

theorem cond_nn (hw : ∀ T, 0 ≤ w T) (hs : 0 < mass w s) (T : Finset ι) :
    0 ≤ conditional w s T := by
  unfold conditional
  split
  · exact div_nonneg (hw _) hs.le
  · exact le_rfl

variable [Fintype ι]

theorem cond_mean (w : Weight ι) (s : Family ι) (f : Weight ι) :
    (∑ T, conditional w s T * f T) = avg w s f := by
  calc
    _ = ∑ T ∈ s, w T / mass w s * f T := by
      rw [← show univ.filter (· ∈ s) = s by ext; simp]
      simp only [conditional, sum_filter,ite_mul,zero_mul]
      simp
    _ = _ := by simp_rw [div_mul_eq_mul_div,avg,Cover.val,div_eq_mul_inv,sum_mul]

theorem swap_coupling {ok : Family ι → Prop} (hw : ∀ t, 0 ≤ w t)
    (hc : ClosedPairs w ok) (hs : ok s) (hr : ∀ t ∈ s, t.card = r)
    (hv : Varies w s i) :
    ∃ π : Finset ι → Finset ι → ℝ, (∀ x y, 0 ≤ π x y) ∧
      (∀ x, ∑ y, π x y = conditional w (yes s i) x) ∧
      (∀ y, ∑ x, π x y = conditional w (no s i) y) ∧
      (∀ x y, 0 < π x y → x ∈ yes s i ∧ y ∈ no s i ∧
        ∃ j ∉ x, insert j (x.erase i) = y) := by
  have h := @coupling (Finset ι) _ (Preorder.lift (fun T : Finset ι => T.erase i))
    _ _ (cond_nn hw hv.1) (cond_nn hw hv.2)
  have hd : ∀ f : Weight ι, (∀ x y : Finset ι, x.erase i ⊆ y.erase i → f x ≤ f y) →
      (∑ T, conditional w (yes s i) T * f T) ≤ ∑ T, conditional w (no s i) T * f T := by
    intro f hf
    rw [cond_mean,cond_mean]
    apply sub_nonpos.mp
    exact compare_averages hw hc hs hr hv (fun x _ y _ _ _ hxy =>
      sub_nonpos.mpr (hf x y (subset_erase.mpr ⟨hxy,notMem_erase _ _⟩)))
  obtain ⟨π,hπ,hrπ,hcπ,hsπ⟩ := h (fun f hf => hd f fun _ _ hxy => hf hxy)
  refine ⟨π,hπ,hrπ,hcπ,?_⟩
  intro x y hpos
  have hx : x ∈ yes s i := by
    by_contra hx
    have hu := hpos.trans_le (single_le_sum (fun j _ => hπ x j) (mem_univ y))
    rw [hrπ] at hu
    simp [conditional,hx] at hu
  have hy : y ∈ no s i := by
    by_contra hy
    have hu := hpos.trans_le (single_le_sum (fun j _ => hπ j y) (mem_univ x))
    rw [hcπ] at hu
    simp [conditional,hy] at hu
  refine ⟨hx,hy,?_⟩
  obtain ⟨hx',hxi⟩ := mem_filter.mp hx
  obtain ⟨hy',hyi⟩ := mem_filter.mp hy
  have hle : x.erase i ⊆ y.erase i :=
    Classical.byContradiction fun hn => hpos.ne' (hsπ x y hn)
  have hxy : x.erase i ⊆ y := hle.trans (erase_subset _ _)
  have hd : (x.erase i).card + 1 = y.card := by
    rw [card_erase_add_one hxi,hr x hx',hr y hy']
  obtain ⟨j,hj,hj'⟩ := exists_eq_insert_iff.mpr ⟨hxy,hd⟩
  have hji : j ≠ i := by
    intro e
    exact hyi (by rw [← hj',← e]; exact mem_insert_self _ _)
  exact ⟨j,fun hm => hj (mem_erase.mpr ⟨hji,hm⟩),hj'⟩

end Mimics.Transport

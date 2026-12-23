module
public import Mimics.RayRounding
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace Mimics.Endpoint
set_option maxHeartbeats 850000
variable {p q : ℝ} {h f : ℝ → ℝ} {Z : List ℝ}

theorem Rounded.inside (hr : Rounded p q h Z) (hp : p ≤ q) :
    ∀ x ∈ Z, x ∈ Icc p q := by
  let d (x : ℝ) := max (max (p-x) (x-q)) 0
  have hz {x : ℝ} (hx : x ∈ Icc p q) : d x = 0 :=
    max_eq_right (max_le (sub_nonpos.mpr hx.1) (sub_nonpos.mpr hx.2))
  have hc : Controls p q d (fun _ => 0) := by
    intro x y hx he hy
    rw [hz ⟨hx.trans he,hy⟩,hz ⟨hx,he.trans hy⟩]
    simp
  have hi : (∫ u in p..q, h u * d u) = ∫ _ in p..q, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp]
    intro u hu;dsimp only;rw [hz hu,mul_zero]
  have hb := hr.2 d _ (by unfold d;fun_prop) hc
  rw [hi,intervalIntegral.integral_zero,sub_zero,sub_zero] at hb
  intro x hx
  have hd : d x ≤ evalRoots Z d := by
    apply List.single_le_sum _ _ (List.mem_map_of_mem hx)
    intro y hy
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    exact le_max_right _ _
  have he := hd.trans ((le_abs_self _).trans hb)
  unfold d at he
  exact ⟨sub_nonpos.mp ((le_max_left _ _).trans ((le_max_left _ _).trans he)),
    sub_nonpos.mp ((le_max_right _ _).trans ((le_max_left _ _).trans he))⟩

def accumulated (p x : ℝ) (f : ℝ → ℝ) := (eVariationOn f (Icc p x)).toReal

theorem accumulated_controls (hb : BoundedVariationOn f (Icc p q)) :
    Controls p q f (fun x => accumulated p x f) := by
  intro x y hx he hy
  have h1 := hb.mono (Icc_subset_Icc le_rfl (he.trans hy))
  have h2 := hb.mono (Icc_subset_Icc hx hy)
  have ha := eVariationOn.Icc_add_Icc f hx he (mem_univ x)
  simp only [univ_inter] at ha
  have hd := h2.dist_le (right_mem_Icc.mpr he) (left_mem_Icc.mpr he)
  rw [Real.dist_eq] at hd
  simp only [accumulated]
  rw [← ha,ENNReal.toReal_add h1 h2]
  linarith

theorem Rounded.bv (hr : Rounded p q h Z) (hp : p ≤ q)
    (hf : ContinuousOn f (Icc p q)) (hb : BoundedVariationOn f (Icc p q)) :
    |evalRoots Z f - ∫ x in p..q, h x*f x| ≤ (eVariationOn f (Icc p q)).toReal := by
  let F := IccExtend hp ((Icc p q).domRestrict f)
  have hc : Continuous F := continuous_IccExtend_iff.mpr hf.domRestrict
  have he {x : ℝ} (hx : x ∈ Icc p q) : F x = f x := IccExtend_of_mem hp _ hx
  have ht : Controls p q F (fun x => accumulated p x f) := by
    intro x y hx hxy hy
    rw [he ⟨hx.trans hxy,hy⟩,he ⟨hx,hxy.trans hy⟩]
    exact accumulated_controls hb x y hx hxy hy
  have hw : evalRoots Z F = evalRoots Z f := by
    unfold evalRoots
    rw [List.map_congr_left (fun x hx => he (hr.inside hp x hx))]
  have hi : (∫ x in p..q, h x*F x) = ∫ x in p..q, h x*f x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp]
    intro x hx;dsimp only;rw [he hx]
  have hh := hr.2 F _ hc ht
  rw [hw,hi] at hh
  exact hh.trans (sub_le_self _ ENNReal.toReal_nonneg)

end Mimics.Endpoint
namespace Mimics.Rays
open Endpoint
variable {u v : ℕ → ℝ} {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ}

theorem ray_discrepancy_bv (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hp : ExteriorPos N n K ρ S)
    (hu : MassScale (radius n K) (sigma N n K ρ S) u)
    (hv : MassScale (radius n K) (fun x => sigma N n K ρ S (-x)) v)
    (k : ℕ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (-v (2*k)) (u (2*k))))
    (hb : BoundedVariationOn f (Icc (-v (2*k)) (u (2*k)))) :
    |evalRoots (truncation n K S u v k) f -
      ∫ x in (-v (2*k))..(u (2*k)), sigma N n K ρ S x * f x| ≤
        (eVariationOn f (Icc (-v (2*k)) (u (2*k)))).toReal := by
  refine (ray_discrepancy hm hp hu hv k).bv ?_ hf hb
  have ht : 0 ≤ radius n K := by unfold radius;positivity
  linarith [hu.above (2*k),hv.above (2*k)]
end Mimics.Rays

module

public import Mimics.QuadContact
public import Mimics.QuadScale

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}


open Filter Topology
def evenTargets (x : Fin t → Fin M) := ∀ i, Even (x i).val

theorem alternating (he : M%2 = 0) (hd : 2*H < M) (x : Fin t → Fin M) :
    ∃ v, Rule H 1 x v ∧
      (evenTargets x → (∀ j, 0 < v j) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ j, v j = base x j + ε * (-1:ℝ)^j.val) ∧
      (¬evenTargets x → v = base x) := by
  by_cases h : evenTargets x
  · have hc : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ j : Fin M, 0 < base x j + e * (-1:ℝ)^j.val := by
      rw [eventually_all]
      intro j
      by_cases hj : ∃ i, x i = j
      · obtain ⟨i,rfl⟩ := hj
        filter_upwards [self_mem_nhdsWithin] with e he'
        rw [base_zero,zero_add,(h i).neg_one_pow,mul_one]
        exact he'
      · have hp := base_pos x j fun i e => hj ⟨i,e.symm⟩
        have hcon : Continuous (fun e : ℝ => base x j + e * (-1:ℝ)^j.val) := by fun_prop
        exact (hcon.continuousAt.eventually (lt_mem_nhds (by simpa using hp))).filter_mono
          nhdsWithin_le_nhds
    obtain ⟨e,hh,he'⟩ := (hc.and (show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin)).exists
    refine ⟨_,⟨fun j => (hh j).le,?_⟩,fun _ => ⟨hh,e,he',fun _ => rfl⟩, fun hn => (hn h).elim⟩
    rw [Nat.add_sub_cancel]
    intro b hb
    have hu : sums (fun j : Fin M => (-1:ℝ)^j.val) b = 0 := by
      simpa [mask_nil] using high_test he [] rfl (D:=H) (by simpa using hd) hb
    rw [sums_add _ (fun j : Fin M => (-1:ℝ)^j.val),hu,mul_zero,add_zero]
  · exact ⟨base x,unchanged H 1 x, fun he' => (h he').elim, fun _ => rfl⟩

theorem finite_example (ht : 0 < t) (he : (t+1)%2 = 0) :
    ∃ V : (Fin t → Fin (3*(t+1))) → Fin (3*(t+1)) → ℝ,
    (∀ x, Rule (band (5/4) (t+1)) 1 x (V x)) ∧
    (∀ x, ¬evenTargets x → V x = base x) ∧
    (∀ x, evenTargets x → ∃ ε : ℝ, 0 < ε ∧ ∀ j, V x j = base x j + ε * (-1:ℝ)^j.val) ∧
    0 < meanPairs 1 V / (t+1:ℕ) ∧ meanPairs 1 V / (t+1:ℕ) ≤ 2 / (t+1:ℕ) := by
  let M := 3*(t+1)
  have hm : 0 < M := by unfold M; omega
  have hl : t+1 ≤ M := by unfold M; omega
  have hd : 2 * band (5/4) (t+1) < M := by
    have h := band_lt (by norm_num : (0:ℝ)<5/4) (Nat.succ_pos t)
    have h1 : (2:ℝ) * band (5/4) (t+1) < M := by unfold M; push_cast at *; linarith
    exact_mod_cast h1
  choose V hV hp hn using alternating (by unfold M;omega : M%2=0) hd (t:=t)
  refine ⟨V,hV,hn,fun x hx => (hp x hx).2,div_pos ?_ (by positivity),
    div_le_div_of_nonneg_right (by simpa using expected_cap hm hl hV) (by positivity)⟩
  let x : Fin t → Fin M := fun i => ⟨2*i.val,by unfold M;omega⟩
  have hx : Function.Injective x := by
    intro i j hij
    have h : 2*i.val = 2*j.val := congrArg Fin.val hij
    exact Fin.ext (by omega)
  have hh : evenTargets x := fun i => ⟨i.val,by simp [x,two_mul]⟩
  let i : Fin t := ⟨0,ht⟩
  let y : Fin 1 → Fin M := fun _ => x i
  have hy : Function.Injective y := fun _ _ _ => Subsingleton.elim _ _
  have hp' : 0 < joint V x y := by
    have hf : 0 < front 1 x := div_pos (pow_pos (norm_pos_iff.mpr ((alt_ne x).mpr hx)) _)
      (mul_pos (pow_pos (by positivity) _) (by exact_mod_cast Nat.factorial_pos (t+1)))
    exact mul_pos hf (mul_pos (pow_pos (norm_pos_iff.mpr ((alt_ne y).mpr hy)) _)
      (prod_pos fun _ _ => (hp x hh).1 _))
  exact positive_hit hV x y hp' (x i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    (mem_image.mpr ⟨0,mem_univ _,rfl⟩)

theorem one_source_limit {c : ℕ → ℝ} (h : ∀ᶠ L in atTop, 0 ≤ c L ∧ c L ≤ 2 / (L:ℝ)) :
    Tendsto c atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_natCast_atTop_atTop.const_div_atTop (2:ℝ)) (h.mono fun _ e => e.1)
    (h.mono fun _ e => e.2)

end Mimics.Quad

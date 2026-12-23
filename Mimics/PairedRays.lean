module
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Mimics.Rays
set_option maxHeartbeats 1000000

/-- Distances to the exterior medians on the two rays. Each factor is
squared later to account for the two units of mass at each median. -/
structure Matched (p q : ℕ → ℝ) (A : ℝ) : Prop where
  pos : ∀ n, 0 < p n ∧ 0 < q n
  far : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ p n ∧ (n:ℝ) ≤ q n
  gap : ∀ n, |p n - q n| ≤ A

variable {p q : ℕ → ℝ} {A m D : ℝ}
theorem medians (hm : 0 < m) (hu : m ≤ 1) (_hd : 0 ≤ D)
    (hp : ∀ n, 0 < p n ∧ |m*p n - (2*n+1:ℝ)| ≤ D)
    (hq : ∀ n, 0 < q n ∧ |m*q n - (2*n+1:ℝ)| ≤ D) :
    Matched p q (2*D/m) := by
  refine ⟨fun n => ⟨(hp n).1,(hq n).1⟩,?_,?_⟩
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop D)] with n hn
    constructor <;> nlinarith [(abs_le.mp (hp n).2).1,(abs_le.mp (hq n).2).1,(hp n).1,(hq n).1]
  intro n
  rw [le_div_iff₀ hm,mul_comm,← abs_of_pos hm,← abs_mul,abs_le]
  obtain ⟨h1,h2⟩ := abs_le.mp (hp n).2
  obtain ⟨h3,h4⟩ := abs_le.mp (hq n).2
  constructor <;> linarith

def correction (p q : ℕ → ℝ) (n : ℕ) (z : ℂ) :=
  z * ((↑(p n - q n) : ℂ) - z) / (↑(p n) * ↑(q n))

def rootProduct (p q : ℕ → ℝ) (z : ℂ) := ∏' n, (1 + correction p q n z)

theorem pair_factor (h : Matched p q A) (n : ℕ) (z : ℂ) :
    1 + correction p q n z = (1-z/(p n:ℂ))*(1+z/(q n:ℂ)) := by
  have h1 : (p n:ℂ) ≠ 0 := by exact_mod_cast (h.pos n).1.ne'
  have h2 : (q n:ℂ) ≠ 0 := by exact_mod_cast (h.pos n).2.ne'
  unfold correction
  push_cast
  field_simp
  ring

theorem compact_bound (h : Matched p q A) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖correction p q n z‖ ≤ R*(A+R)*(1/(n:ℝ)^2) := by
  filter_upwards [h.far,eventually_gt_atTop 0] with n hn h0 z hz
  have h1 := (h.pos n).1
  have h2 := (h.pos n).2
  have ha := (abs_nonneg _).trans (h.gap n)
  have hr := (norm_nonneg _).trans hz
  rw [correction,norm_div,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos h1,abs_of_pos h2,mul_one_div]
  have he : ‖(↑(p n-q n):ℂ)-z‖ ≤ A+R := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (h.gap n) hz
  rw [sq]
  gcongr <;> first | exact hn.1 | exact hn.2

theorem uniform (h : Matched p q A) :
    HasProdLocallyUniformlyOn (fun n z => 1+correction p q n z) (rootProduct p q) Set.univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f:=fun z => z) continuousOn_id
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (R*(A+R))
  refine Summable.hasProdUniformlyOn_nat_one_add hK hs ?_ (fun n => ?_)
  · filter_upwards [compact_bound h R] with n hn z hz using hn z (hR z hz)
  · unfold correction
    fun_prop

theorem entire (h : Matched p q A) : Differentiable ℂ (rootProduct p q) := by
  have hu := uniform h
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hu
  refine differentiableOn_univ.mp (hu.differentiableOn (Eventually.of_forall fun s => ?_) isOpen_univ)
  apply Differentiable.differentiableOn
  apply Differentiable.fun_finsetProd
  intro n _
  unfold correction
  fun_prop

theorem limit (h : Matched p q A) (z : ℂ) :
    Tendsto (fun k => ∏ n ∈ range k, (1-z/(p n:ℂ))*(1+z/(q n:ℂ)))
      atTop (𝓝 (rootProduct p q z)) := by
  simp_rw [← pair_factor h]
  exact ((uniform h).hasProd (Set.mem_univ z)).tendsto_prod_nat

theorem nonzero (h : Matched p q A) (z : ℂ)
    (hp : ∀ n, z ≠ (p n:ℂ)) (hq : ∀ n, z ≠ -(q n:ℂ)) : rootProduct p q z ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable (f:=fun n => correction p q n z)
  · intro n
    have h1 : (p n:ℂ) ≠ 0 := by exact_mod_cast (h.pos n).1.ne'
    have h2 : (q n:ℂ) ≠ 0 := by exact_mod_cast (h.pos n).2.ne'
    rw [pair_factor h]
    apply mul_ne_zero
    · intro he
      apply hp n
      have hh := (div_eq_iff h1).mp (sub_eq_zero.mp he).symm
      simpa using hh
    · intro he
      apply hq n
      field_simp at he
      linear_combination he
  · have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (‖z‖*(A+‖z‖))
    refine hs.of_norm_bounded_eventually_nat ?_
    filter_upwards [compact_bound h ‖z‖] with n hn
    simpa using hn z le_rfl

theorem entire_mask (h : Matched p q A) (L : ℕ) (r : Fin L → ℝ) :
    Differentiable ℂ (fun z => (∏ j, (z-(r j:ℂ))) * (rootProduct p q z)^2) := by
  apply Differentiable.mul
  · apply Differentiable.fun_finsetProd
    intro j _
    fun_prop
  · exact (entire h).pow 2
end Mimics.Rays

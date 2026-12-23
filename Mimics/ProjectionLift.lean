module

public import Mimics.ProjectionHits
public import Mimics.TheoremB

@[expose] public section
/-! Transport the projected second moment through the unchanged loss,
circle, limit and extreme-point arguments. See the revision ledger
for the exact list of inherited proofs. -/
noncomputable section

open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}
open scoped ComplexOrder
variable {n r : ℕ}

theorem energy_sum_projection (hm : 0 < M) (hl : t+s ≤ M) (hL : 1 < t+s) (hs : 0 < s) :
    ∑ x : Fin t → Fin M, ∑ j ∈ sitesOf x, jetEnergy s x j =
      s * (t * (π^2 * (((t+s:ℕ):ℝ)+1) / (3*M*(t+s:ℕ)))) := by
  have he (x : Fin t → Fin M) :
      ∑ j ∈ sitesOf x, jetEnergy s x j =
        s * ∑ j ∈ sitesOf x, extra (fourier M (t+s)) (jet (t+s) j) x := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => jet_weight hm hl hs x hj
  simp_rw [he,←mul_sum]
  rw [variance_total hm hl hL (by omega : t < t+s)]

theorem energy_bill_projection (hm : 0 < M) (hl : t+s ≤ M) (hL : 1 < t+s) (hs : 0 < s)
    {β A δ : ℝ} (hc : avg M (t+s) t (fun T =>
      ((T \ centers (t+s) t β A T).card:ℝ)) ≤ δ*M) :
    let L := ((t+s:ℕ):ℝ)
    (t/L * (1-t/L) * ((L+1)/M) / 3 - 4*δ)*π^2*L ≤ energyAt M t s β A := by
  let Y := centers (M:=M) (t+s) t β A
  have hy (T : Finset (Fin M)) : Y T ⊆ T := fun j hj => ((center_iff ..).mp hj).1
  have he : ∑ x : Fin t → Fin M, ∑ j ∈ sitesOf x, jetEnergy s x j =
      (∑ x : Fin t → Fin M, ∑ j ∈ sitesOf x \ Y (sitesOf x), jetEnergy s x j) +
      energyAt M t s β A := by
    unfold energyAt energy
    rw [←sum_add_distrib]
    exact sum_congr rfl fun x _ => (sum_sdiff (hy (sitesOf x))).symm
  have hb := (loss_bound hm hl hs Y).trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [energy_sum_projection hm hl hL hs] at he
  dsimp only
  calc
    _ = s * (t * (π^2 * (((t+s:ℕ):ℝ)+1) / (3*M*(t+s:ℕ)))) -
        δ*M*(4*π^2*(((t+s:ℕ):ℝ)/M)) := by
      have hh : (0:ℝ) < (t+s:ℕ) := by exact_mod_cast (show 0 < t+s by omega)
      field_simp
      push_cast
      ring
    _ ≤ _ := by rw [he];exact sub_le_iff_le_add'.mpr (add_le_add_left hb _)

end Mimics.Quad

open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}
open scoped ComplexOrder
variable {n r : ℕ}
open MeasureTheory Filter Topology
variable {a p β A δ ε γ B u : ℝ}

theorem strong_of_data_projection (hf : CircleData M t s H β A δ ε)
    (he : 0 < ε) (hL : 1 < t+s) (hr : u ≤ charge M (t+s) t δ) :
    ∃ w, StrongCircle M (t+s) H (2*ε*u) w := by
  obtain ⟨hm,hs,hl,hev,hw,hc,V,hv,hg⟩ := hf
  obtain h := energy_bill_projection hm hl hL hs hc
  refine strong_of_rule hm hs hl hev hw hv (le_trans ?_ hg)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)).trans h) (by positivity)

end Mimics.Quad

open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}
open scoped ComplexOrder
variable {n r : ℕ}
open Filter Topology MeasureTheory
variable {a B p β γ r δ : ℝ} {P : Measure Counts}

theorem hits_reserved_projection (ha : a ∈ Set.Ioo (0:ℝ) 1) (hr : Reserved a B p β γ r)
    (hd : 0 < δ) (hd' : δ < a*p*(1-p)/24) :
    ∃ A, 2 ≤ A ∧ 0 < epsilon a A γ ∧ 0 < rate a p ∧
    ∀ᶠ i : ℕ in atTop, ∃ w, StrongCircle (size a (i+1)) (i+1) (band B (i+1))
      (2 * epsilon a A γ * rate a p) w := by
  obtain ⟨A,hA,hu⟩ := good_reserved ha hr hd
  have he := epsilon_pos ha.1 A γ
  have hp := hr.1
  have hn : 0 < rate a p := by
    have := ha.1
    have := hp.1
    have := sub_pos.mpr hp.2
    unfold rate
    positivity
  refine ⟨A,hA,he,hn,?_⟩
  have hs := scheme ha hp
  filter_upwards [hu,hs.lr.eventually (le_mem_nhds (show a/2 < a by linarith [ha.1])),
    charge_margin ha hp hd',eventually_gt_atTop (0:ℕ)] with i hi hq hC hi'
  have hk := kept_lt hp (Nat.succ_pos i)
  have hc := hs.col i
  have hL := Nat.add_sub_of_le hk.le
  obtain ⟨h1,h2⟩ := hr.2.2.2.2.2 (i+1) (Nat.succ_pos i)
  have h : CircleData (size a (i+1)) (kept p (i+1)) (i+1-kept p (i+1)) (band B (i+1))
      β A δ (epsilon a A γ) := by
    refine ⟨hs.pos i,Nat.sub_pos_of_lt hk,by rw [hL];exact hc,size_even _ _,by rw [hL];exact h1,
      by rw [hL];exact hi,?_⟩
    exact perturbation ha.1 (by omega) (by rw [hL];exact hc) (by rw [hL];exact hq)
      (size_even _ _) hr.2.1 hA h2
  have hh := strong_of_data_projection h he (by omega) (u:=rate a p) (by rw [hL]; exact hC)
  rw [hL] at hh
  exact hh

theorem hits_projection (ha : 0 < a) (ha' : a < 1) (hb : 0 < B)
    (hp : Sampled a P) (h : a * B < threshold P) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      ∃ w, StrongCircle (size a (i+1)) (i+1) (band B (i+1)) c w := by
  obtain ⟨_,_,p,β,γ,r,hr⟩ := reserve ha ha' hb hp h
  have : 0 < a*p*(1-p)/24 :=
    div_pos (mul_pos (mul_pos ha hr.1.1) (sub_pos.mpr hr.1.2)) (by norm_num)
  obtain ⟨A,_,he,hp',hh⟩ := hits_reserved_projection ⟨ha,ha'⟩ hr (half_pos this) (half_lt_self this)
  exact ⟨_,mul_pos (mul_pos two_pos he) hp',hh⟩

end Mimics.Quad

open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}
variable {P : Measure Counts}

theorem limit_exists_projection (ha : 0 < a) (ha' : a < 1) (hb : 0 < B)
    (hp : Sampled a P) (h : a * B < threshold P) :
    ∃ c : ℝ, 0 < c ∧ ∃ μ, Approaches a B c μ := by
  obtain ⟨c,hc,hf⟩ := hits_projection ha ha' hb hp h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  let l := fun i : ℕ => i+N+1
  have hl (i : ℕ) : ∃ w, StrongCircle (size a (l i)) (l i) (band B (l i)) c w :=
    hN _ (show N ≤ i+N by omega)
  choose W hw using hl
  obtain ⟨μ,_,φ,hφ,hh⟩ := isCompact_univ.tendsto_subseq (x:=fun i => approx (hw i))
    (fun _ => Set.mem_univ _)
  have ht : Tendsto l atTop atTop := tendsto_atTop_mono
    (fun i => show i ≤ l i by unfold l; omega) tendsto_id
  exact ⟨c,hc,μ,l ∘ φ,fun i => W (φ i),fun i => hw (φ i),ht.comp hφ.tendsto_atTop,hh⟩

end Mimics.Quad

open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}
open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}
variable {μ : ProbabilityMeasure Path3} {P : Measure Counts} {b : ℝ}

theorem stable_positive_projection (ha : 0 < a) (ha' : a < 1) (hB : 0 < B)
    (hp : Sampled a P) (h : a*B < threshold P) :
    ∃ μ, StablePath ha B μ ∧ 0 < moment0 fall2 μ := by
  obtain ⟨b,hb,hu⟩ := exists_between ((lt_div_iff₀' ha).mpr h)
  have hh := (lt_div_iff₀' ha).mp hu
  obtain ⟨c,hc,μ,ht⟩ := limit_exists_projection ha ha' (hB.trans hb) hp hh
  exact ⟨μ,approach_stable ha ha' (hB.trans hb) hp hh hb ht,
    (mul_pos hc ha).trans_le (limit_moments ha ht).2.2⟩

end Mimics.Quad

open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}
open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}
variable {μ ν κ : ProbabilityMeasure Path3} {S T : Set (ProbabilityMeasure Path3)}

theorem pool_max_projection {P : Measure Counts} (ha : 0 < a) (ha' : a < 1) (hB : 0 < B)
    (hp : Sampled a P) (h : a * B < threshold P) :
    ∃ μ, ExtremeLaw (pool ha B) μ ∧ 0 < moment0 fall2 μ ∧
      ∀ ν ∈ pool ha B, moment0 fall2 ν ≤ moment0 fall2 μ := by
  obtain ⟨μ,hμ,he⟩ := stable_positive_projection ha ha' hB hp h
  exact max_contact (pool_closed ha B) ⟨μ,⟨hμ.1,hμ.2.2⟩,he⟩

end Mimics.Quad

open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}
open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}
variable {μ ν κ : ProbabilityMeasure Path3} {S T : Set (ProbabilityMeasure Path3)}
variable {E : Set Path3} {ha : 0 < a}

theorem ergodic_positive_projection {P : Measure Counts} (ha : 0 < a) (ha' : a < 1) (hB : 0 < B)
    (hp : Sampled a P) (h : a * B < threshold P) :
    ∃ Q : Measure Counts, IsProbabilityMeasure Q ∧ ShiftErgodic Q ∧
      (∀ᵐ N ∂Q, ∀ j, N j ≤ 2) ∧ (∫ N, (N 0:ℝ) ∂Q) = a ∧ 0 < contact Q ∧
      ∀ θ : ℝ, Mimic B (fixed ha θ Q) := by
  obtain ⟨ν,hν,_⟩ := stable_positive_projection ha ha' hB hp h
  obtain ⟨μ,hμ,hh,_⟩ := pool_max_projection ha ha' hB hp h
  have he := mean_unique hB hμ.1 (ν:=ν) ⟨hν.1,hν.2.2⟩
  exact ⟨asCounts μ,counts_prob _,counts_ergodic hB hμ,counts_bound _,
    (counts_moment μ Nat.cast).trans (he.trans hν.2.1),
    hh.trans_eq (counts_moment μ fall2).symm,path_mimic ha hμ.1.2⟩

end Mimics.Quad

open MeasureTheory Work2.Model
namespace Mimics

theorem theorem_B_projection : TheoremB := by
  intro a B ha hu hb P hp hs
  obtain ⟨hw,hp',_⟩ := Quad.reserve ha hu hb hp hs
  obtain ⟨Q,hq,he,hc,hm,hd,hf⟩ := Quad.ergodic_positive_projection ha hu hb hp hs
  exact ⟨hw,fun θ _ => hp' θ,Q,hq,he,hc,hd,fun θ _ => hf θ,
    fun _ hη => Quad.independent_mimic hb hc hf hη,Quad.flow_ergodic ha he,
    Quad.intensity ha he.1 hc hm,Quad.ordered ha he.1 hc⟩

end Mimics

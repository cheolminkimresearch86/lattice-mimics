module

public import Mimics.DensitySampling
public import Mimics.Patterns
public import Mimics.Factorial

@[expose] public section
/-! Site tuples in the sampled law. A repeated index gives no ordered
occurrence injection. For an injection we recover the determinant at
the physical locations, with its exact Jacobian. -/
noncomputable section
open Work2.Model Work2.Model.Config MeasureTheory Set
namespace Mimics.Sampling

variable {r : ℕ} {a : ℝ} {P : Measure Counts}

def active (s : Sites r) : Set Counts :=
  {N | Function.Injective s ∧ ∀ i, N (s i) = 1}

theorem active_meas (s : Sites r) : MeasurableSet (active s) := by
  have he : active s = { _N : Counts | Function.Injective s} ∩
      ⋂ i, {N : Counts | N (s i) = 1} := by ext N; simp [active]
  rw [he]
  exact (MeasurableSet.const _).inter
    (MeasurableSet.iInter fun i => measurable_pi_apply (s i) (measurableSet_singleton _))

theorem active_mass (h : Sampled a P) (s : Sites r) :
    P.real (active s) = (Arc.block a s).det := by
  by_cases hi : Function.Injective s
  · have ht := Binary.labelled (Binary.decodes h) s hi
    rw [map_measureReal_apply Binary.decode_meas (by
      have he : Binary.test s = Binary.hit (Finset.univ.image s) := by
        ext x; simp [Binary.test, Binary.hit]
      rw [he]
      exact (Binary.hit_clopen _).1.measurableSet)] at ht
    have he : Binary.decode ⁻¹' Binary.test s = active s := by
      ext N; simp [Binary.test, Binary.decode, active, hi]
    rw [he] at ht
    exact ht
  · have he : active s = ∅ := by ext N; simp [active,hi]
    rw [he, measureReal_empty]
    unfold Function.Injective at hi
    push Not at hi
    obtain ⟨i,j,hij,hne⟩ := hi
    symm
    apply Matrix.det_zero_of_row_eq hne
    funext k
    simp [Arc.block, hij]

theorem active_physical (h : Sampled a P) (θ : ℝ) (s : Sites r) :
    P.real (active s) = a^r * sineDensity (loc a θ s) := by
  let A := Matrix.of fun i j => Work2.sineKernel (loc a θ s i - loc a θ s j)
  have he : Arc.block a s = a • A := by
    ext i j
    simp only [Arc.block, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, A, loc, site, Kernel]
    congr 2
    ring
  rw [active_mass h, he, Matrix.det_smul, Fintype.card_fin]
  rfl

theorem label_injective {N : Counts} (hn : ∀ j, N j ≤ 1) :
    Function.Injective (@Sigma.fst ℤ (fun j => Fin (N j))) := by
  rintro ⟨j,x⟩ ⟨k,y⟩ (he : j = k)
  subst k
  have hj := hn j
  exact congrArg (Sigma.mk j) (Fin.ext (by omega : x.val = y.val))

theorem site_pattern_inj {N : Counts} (hn : ∀ j, N j ≤ 1) :
    Function.Injective (SitePattern (n := r) N) := by
  intro l m he
  apply Function.Embedding.ext
  intro i
  exact label_injective hn (congrFun he i)

theorem active_range {N : Counts} (hn : ∀ j, N j ≤ 1) (s : Sites r) :
    N ∈ active s ↔ s ∈ range (SitePattern N) := by
  constructor
  · rintro ⟨hi,h⟩
    let l : Fin r ↪ GridLabels N := {
      toFun := fun i => ⟨s i, ⟨0,by rw [h i]; decide⟩⟩
      inj' := fun _ _ he => hi (congrArg Sigma.fst he) }
    exact ⟨l,rfl⟩
  · rintro ⟨l,rfl⟩
    refine ⟨fun i j he => l.injective (label_injective hn he), fun i => ?_⟩
    have h1 := (l i).2.isLt
    have h2 := hn (l i).1
    change N (l i).1 = 1
    omega

def term (a θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ) (s : Sites r) : Counts → ℂ :=
  (active s).indicator (fun _ => F (loc a θ s))

theorem label_series (ha : 0 < a) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ)
    {N : Counts} (hn : ∀ j, N j ≤ 1) :
    Summable (fun l : Fin r ↪ (grid ha θ N).Label => F (fun i => (l i).1)) ∧
      (grid ha θ N).factorialSum F = ∑' s, term a θ F s N := by
  let e := (Equiv.refl (Fin r)).embeddingCongr (labelEquiv ha θ N)
  let g (l : Fin r ↪ GridLabels N) := F (loc a θ (SitePattern N l))
  have hs : Summable g := (summable_grid ha θ F).comp_injective (site_pattern_inj hn)
  have hsum : Summable (fun l : Fin r ↪ (grid ha θ N).Label => F (fun i => (l i).1)) :=
    e.summable_iff.mp hs
  refine ⟨hsum, ?_⟩
  have hu : Function.support (fun s => term a θ F s N) ⊆ range (SitePattern N) := by
    intro s he
    by_contra h
    exact he (indicator_of_notMem (mt (active_range hn s).mp h) _)
  rw [← (site_pattern_inj hn).tsum_eq hu]
  unfold Config.factorialSum
  rw [← e.tsum_eq]
  apply tsum_congr
  intro l
  unfold term
  rw [indicator_of_mem ((active_range hn _).mpr ⟨l,rfl⟩)]
  rfl

end Mimics.Sampling

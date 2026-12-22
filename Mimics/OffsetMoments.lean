module

public import Mimics.OffsetClip
public import Mimics.OffsetAdjoint

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {f g : ℝ → ℝ}

def commutator (n k : ℕ) (f g : ℝ → ℝ) (p : ℝ × ℝ) :=
  (clip n (p.1+1*p.2) - clip n p.1) * linked 1 k f g p

theorem commutator_limit (hν : OnUnit ν) (hf : Regular f) (hg : Regular g) (k : ℕ) :
    Tendsto (fun n => ∫ p, commutator n k f g p ∂(volume.prod ν)) atTop
      (𝓝 (∫ p, linked 1 (k+1) f g p ∂(volume.prod ν))) := by
  have hc := hf.cont
  have hd := hg.cont
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_)
    (linked_int hν hf hg 1 k).norm ?_ ?_
  · unfold commutator linked
    have := clip_cont n
    fun_prop
  · intro n
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae hν] with p hp
    rw [commutator,norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    refine (clip_diff _ _ _).trans ?_
    rw [one_mul,Real.norm_of_nonneg hp.1]
    exact hp.2.le
  · filter_upwards with p
    apply tendsto_const_nhds.congr'
    filter_upwards [clip_eventual (p.1+1*p.2),clip_eventual p.1] with n h1 h2
    rw [commutator,h1,h2,linked,linked]
    ring

theorem commutator_zero (hν : OnUnit ν) (hf : Regular f) (hg : Regular g) {k : ℕ}
    (hz : ∀ x, moment ν 1 k f x = 0) (hw : ∀ x, moment ν (-1) k g x = 0) (n : ℕ) :
    (∫ p, commutator n k f g p ∂(volume.prod ν)) = 0 := by
  have hi := linked_int hν hf hg 1 k
  have h1 := hi.bdd_mul (f := fun p : ℝ × ℝ => clip n (p.1+1*p.2))
    (by have := clip_cont n;fun_prop) (ae_of_all _ (fun p => clip_norm n _))
  have h2 := hi.bdd_mul (f := fun p : ℝ × ℝ => clip n p.1)
    (by have := clip_cont n;fun_prop) (ae_of_all _ (fun p => clip_norm n _))
  unfold commutator
  simp_rw [sub_mul]
  rw [integral_sub h1 h2,paired_shift hν hf hg 1 k (clip_cont n) (clip_norm n),
    paired hν hf hg 1 k (clip_cont n) (clip_norm n)]
  simp [hz,hw]

theorem next_moment (hν : OnUnit ν) (hf : Regular f) {k : ℕ}
    (hz : ∀ x, moment ν 1 k f x = 0) (x : ℝ) : moment ν 1 (k+1) f x = 0 := by
  have hg := moment_regular hν hf 1 (k+1)
  have hw := moment_vanish hν hf (moment_reverse hν hf hz) 1 (k+1)
  have hl := commutator_limit hν hf hg k
  simp_rw [commutator_zero hν hf hg hz hw] at hl
  rw [link_eval hν hf hg] at hl
  exact moment_zero hg (tendsto_nhds_unique hl tendsto_const_nhds) x

theorem all_moments (hν : OnUnit ν) (hf : Regular f)
    (hz : ∀ x, (∫ y, f (x+y) ∂ν) = 0) (k : ℕ) :
    ∀ x, (∫ y, y^k * f (x+y) ∂ν) = 0 := by
  have h (n : ℕ) : ∀ x, moment ν 1 n f x = 0 := by
    induction n with
    | zero => simpa [moment] using hz
    | succ n ih => exact next_moment hν hf ih
  simpa only [moment,one_mul] using h k

end Mimics.Alignment

module

public import Mimics.SevenSupply

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle
variable {N M L r l : ℕ}
theorem pos_one {ι : Type} (G : Blocks ι M) : Function.Injective G.pos := by
  intro i j h
  by_contra hn
  have := G.sep i j hn;omega

def grid (h : Size N M) : Blocks (Cand N) M where
  pos i := 1+256*i.val
  room i := by have := h.wide; have := h.large;omega
  sep i j hn := by rw [Ne,Fin.ext_iff] at hn;omega

theorem grid_sparse (h : Size N M) : Sparse (grid h) := by
  unfold Sparse grid
  dsimp
  constructor
  · intro i j hn; have he : i.val ≠ j.val := fun e => hn (Fin.ext e);omega
  · intro i; have := h.wide; have := h.large;omega

def slot (h : Size N M) (r l : ℕ) :=
  univ.filter fun i => (grid h).pos i+3 ∈ Ico r (r+l)
theorem slot_mem (h : Size N M) (i : Cand N) :
    i ∈ slot h r l ↔ r ≤ 4+256*i.val ∧ 4+256*i.val < r+l := by
  simp [slot,grid]; omega

theorem select_grid (h : Size N M) (hl : 2048 ≤ l) (hr : r+l ≤ 4*N+1) :
    let f := selectC hl hr
    let G := grid h
    Function.Injective f ∧ univ.image f ⊆ slot h r l ∧
    (∀ i ∈ univ.image f, G.pos (succC i) = G.pos i + 256) ∧
    (∀ k, G.pos (f k) + 6 < M) ∧
    (∀ i j, i ≠ j → G.pos (f i) + 6 < G.pos (f j) ∨ G.pos (f j) + 6 < G.pos (f i)) := by
  intro f G
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j he
    rw [Fin.ext_iff] at he ⊢
    simp only [f,selectC] at he;omega
  · intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    rw [slot_mem]; simp only [f,selectC];omega
  · intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    simp only [succC,f,selectC,G,grid];split <;> dsimp <;> omega
  · intro i; have := h.wide
    simp only [G,grid,f,selectC];omega
  · intro i j hn
    rw [Ne,Fin.ext_iff] at hn
    simp only [G,grid,f,selectC];omega

def decay (η : ℝ) := min (η^2/(2048*14)) (η/(2048*8))
theorem decay_pos {η : ℝ} (h : 0 < η) : 0 < decay η := by unfold decay;positivity
def exposure (h : Size N M) (hl : L ≤ M) :=
  cycleExposure (grid h) (Nat.zero_lt_of_lt h.wide) hl

theorem supply_interval (h : Size N M) (hL : L ≤ M) {η : ℝ} (hη : 0 < η)
    (he : 2*η ≤ E (prob M L) (hitTwin (Nat.zero_lt_of_lt h.wide) 0))
    (hl : 2048 ≤ l) (hr : r+l ≤ 4*N+1) :
    Pr (exposure h hL).w (fun z => supply (slot h r l) reserve
      ((exposure h hL).p z) < η/2048 * l/2) ≤ 5*exp (-(decay η)*l) := by
  let f := selectC hl hr
  let I := univ.image f
  let G := grid h
  have hm := Nat.zero_lt_of_lt h.wide
  obtain ⟨hf,hi,hj,hk,hb⟩ := select_grid h hl hr
  have hv := supply_bound G hm hL (grid_sparse h) I (η/2048*l)
  have ht := twin_tail hm hL (G.pos ∘ f) (by omega) (block_inj hm _ hk hb) hη he
  have hq : (l:ℝ) ≤ 2048*((l/1024:ℕ):ℝ) := by exact_mod_cast (by omega : l ≤ 2048*(l/1024))
  have hh : Pr (prob M L) (fun U => ((liveSet G I U).card:ℝ) < η/2048*l) ≤
      exp (-((l/1024:ℕ):ℝ)*η^2/14)*2 := by
    refine (monoPr (prob_law hm hL) ?_).trans ht
    intro U hu'
    have hu : totalHit hm (G.pos ∘ f) U ≤ ((liveSet G I U).card:ℝ) := by
      unfold totalHit liveSet I
      rw [← sum_boole, sum_image hf.injOn]
      refine sum_le_sum fun k _ => ?_
      simp only [Function.comp_apply,hitTwin,ind]
      split
      next h => have he := twin_eligible hm G U (f k) h;split;exact le_rfl;contradiction
      next => split <;> norm_num
    exact hu.trans_lt (hu'.trans_le
      (by nlinarith [mul_le_mul_of_nonneg_left hq hη.le]))
  refine (monoPr (exposure h hL).hw (fun z hz =>
    lt_of_le_of_lt (slot_mono hi ((exposure h hL).p z) _) hz)).trans (hv.trans ?_)
  have h1 : exp (-((l/1024:ℕ):ℝ)*η^2/14) ≤ exp (-(decay η)*l) := by
    rw [exp_le_exp]
    unfold decay
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg η),
      mul_le_mul_of_nonneg_right (min_le_left (η^2/(2048*14)) (η/(2048*8))) (Nat.cast_nonneg l)]
  have h2 : exp (-(η/2048*l)/8) ≤ exp (-(decay η)*l) := by
    rw [exp_le_exp]
    unfold decay
    linarith [mul_le_mul_of_nonneg_right (min_le_right (η^2/(2048*14)) (η/(2048*8))) (Nat.cast_nonneg l)]
  linarith only [h1,h2,hh,exp_pos (-(decay η)*l)]

open Mimics.Cycle MeasureTheory Filter
open scoped Classical
variable {N M L : ℕ}
theorem usable_free (h : Size N M) (hl : L ≤ M) (z : Scene M (Cand N)) (i : Cand N)
    {d : ℝ} (hd : 0 < d) (hu : usable d ((exposure h hl).p z i)) :
    Eligible (grid h) z.1.1 i ∧ ¬ incident z.2 i ∧
    (exposure h hl).p z i = (1+exp (-force (grid h) z.1.1 i))⁻¹ := by
  change usable d (refresh (fugacity (grid h) z.1.1) z.1.2 z.2 i) at hu
  have he : ¬incident z.2 i := by
    intro hi;rw [refresh,ite_eq_left hi] at hu;split at hu <;> linarith [hu.1,hu.2]
  have hs : Eligible (grid h) z.1.1 i := by
    by_contra hn
    rw [refresh,ite_eq_right he,fugacity,ite_eq_right hn,zero_div] at hu;linarith [hu.1]
  refine ⟨hs,he,?_⟩
  change refresh (fugacity (grid h) z.1.1) z.1.2 z.2 i = _
  rw [refresh,ite_eq_right he,fugacity,ite_eq_left hs,exp_neg]
  field_simp;ring

def Stock (h : Size N M) (hl : L ≤ M) (p c k : ℝ) :=
  ∀ r l : ℕ, 2048 ≤ l → r+l ≤ 4*N+1 →
    Pr (exposure h hl).w (fun z => supply (slot h r l) p ((exposure h hl).p z) < c*l) ≤
      5*exp (-k*l)

theorem lemma_7_2 {a : ℝ} {P : Measure Counts} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ p c k : ℝ, 0 < p ∧ 0 < c ∧ 0 < k ∧ ∀ᶠ m in atTop,
      ∀ N, ∀ h : Size N (period m), Stock h (modes_lt ha m).le p c k := by
  obtain ⟨η,hη,he⟩ := twin_pos ha hp
  refine ⟨reserve,η/2048/2,decay η,reserve_pos,by positivity,
    decay_pos hη,?_⟩
  filter_upwards [he] with m hm
  intro N h r l hl hr
  rw [show η/2048/2 * l = η/2048*l/2 by ring]
  exact supply_interval h (modes_lt ha m).le hη hm hl hr

end Mimics.Seven

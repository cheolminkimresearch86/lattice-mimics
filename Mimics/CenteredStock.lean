module

public import Mimics.FreeCenters
public import Mimics.DriftField

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000
open Mimics.Cycle MeasureTheory Filter
open scoped Classical
variable {N M L r l : ℕ}

/-- Centre the finite coordinates at zero. The deleted border contains no
candidate of the centred residue class. -/
def trimSize (N : ℕ) := 128*((N-2)/128)+2
def border (N : ℕ) := 2*(N-trimSize N)
def centerPos (N : ℕ) (i : Cand (trimSize N)) : ℤ :=
  4 + 256*(i.val:ℤ) - 2*(trimSize N:ℤ)

theorem trim_size (h : Size N M) (hn : 130 ≤ N) : Size (trimSize N) M := by
  have := h.wide
  unfold trimSize
  constructor <;> omega

theorem centers_exact (hn : 130 ≤ N) (x : ℤ) :
    (∃ i : Cand (trimSize N), centerPos N i = x) ↔
    256 ∣ x ∧ -2*(N:ℤ)+4 ≤ x ∧ x ≤ 2*(N:ℤ)-4 := by
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    unfold centerPos trimSize at *
    omega
  · rintro ⟨⟨k,rfl⟩,hl,hu⟩
    refine ⟨⟨(k+(((N-2)/128:ℕ):ℤ)).toNat,by unfold trimSize;omega⟩,?_⟩
    unfold centerPos trimSize
    dsimp
    omega

def centeredSlot (N r l : ℕ) := univ.filter fun i : Cand (trimSize N) =>
  (r:ℤ) - 2*N ≤ centerPos N i ∧ centerPos N i < (r:ℤ)+l-2*N

theorem centered_mem (h : Size (trimSize N) M) (hn : 130 ≤ N) (i : Cand (trimSize N))
    (hi : i ∈ slot h (r-border N) (l-2*border N)) : i ∈ centeredSlot N r l := by
  rw [slot_mem] at hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  unfold centerPos
  unfold border trimSize at *
  omega

def CenteredStock (h : Size (trimSize N) M) (hl : L ≤ M) (p c k : ℝ) :=
  ∀ r l : ℕ, 4096 ≤ l → r+l ≤ 4*N+1 →
    Pr (exposure h hl).w (fun z => supply (centeredSlot N r l) p ((exposure h hl).p z) < c*l) ≤
      5*exp (-k*l)

theorem trim_stock (h : Size (trimSize N) M) (hn : 130 ≤ N) (hL : L ≤ M)
    {p c k : ℝ} (hc : 0 < c) (hk : 0 < k) (hs : Stock h hL p c k) :
    CenteredStock h hL p (c/2) (k/2) := by
  intro r l hl hr
  let t := l-2*border N
  have hb : 2*border N ≤ 508 := by unfold border trimSize;omega
  have ht : 2048 ≤ t := by unfold t;omega
  have hu : r-border N+t ≤ 4*trimSize N+1 := by unfold t border trimSize at *;omega
  have hd : (l:ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast (show l ≤ 2*t by unfold t;omega)
  have hm : slot h (r-border N) t ⊆ centeredSlot N r l := fun i hi => centered_mem h hn i hi
  refine (monoPr (exposure h hL).hw ?_).trans ((hs _ _ ht hu).trans ?_)
  · intro z hz
    exact (slot_mono hm _ _).trans_lt (hz.trans_le (by nlinarith))
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [exp_le_exp]
    nlinarith

theorem lemma_7_2_centered {a : ℝ} {P : Measure Counts} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : Sampled a P) :
    ∃ p c k : ℝ, 0 < p ∧ 0 < c ∧ 0 < k ∧ ∀ᶠ m in atTop,
      ∀ N, ∀ h : Size N (period m), ∀ hn : 130 ≤ N,
        CenteredStock (trim_size h hn) (modes_lt ha m).le p c k := by
  obtain ⟨p,c,k,hp,hc,hk,hs⟩ := lemma_7_2 ha hp
  refine ⟨p,c/2,k/2,hp,by positivity,by positivity,?_⟩
  filter_upwards [hs] with m hm N h hn
  exact trim_stock (trim_size h hn) hn _ hc hk (hm _ _)

end Mimics.Cuts

module

public import Mimics.MeanError

@[expose] public section
noncomputable section
namespace Mimics.Frequency
open MeasureTheory Filter Topology Mimics.Gaps Mimics.Parity Mimics.Binary
variable {P : Measure Counts}

open Finset Mimics.Cover

theorem mean_formula [IsProbabilityMeasure P] (q : ℕ) :
    mean P q = ∑ T, localLaw P (sites q) T * line (read q T) := by
  have h := integral_local (P := P) (sites q) (fun T => (line (read q T) : ℝ))
  simp_rw [read_eq] at h
  exact h

theorem local_bits (Q : Measure Ω) (q : ℕ) (T : Finset (Fin q)) :
    localLaw (Q.map encode) (sites q) T = Q.real (cylinder (sites q) T) := by
  have he : encode ⁻¹' {N | observe (sites q) N = T} = cylinder (sites q) T := by
    have h (x : Ω) : decode (encode x) = x := by
      funext j
      cases hj : x j <;> simp [decode,encode,hj]
    ext x
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,observe,cylinder,h]
  rw [localLaw,map_measureReal_apply encode_meas (observe_meas _ _),he]

theorem rho_of_means {Q : ℕ → Measure Counts} (g : StationaryBits P)
    (h : ∀ i, StationaryBits (Q i))
    (hc : ∀ q, Tendsto (fun i => mean (Q i) q) atTop (𝓝 (mean P q))) :
    Tendsto (fun i => rho (Q i)) atTop (𝓝 (rho P)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos he)
  let q := n+1
  have hq : 0 < q := Nat.succ_pos n
  have ht : 1 / (q:ℝ) < ε/2 := by simpa [q] using hn
  have ha := per_site g hq
  filter_upwards [Metric.tendsto_nhds.mp ((hc q).div_const (q:ℝ)) (ε/2) (half_pos he)]
    with i hi
  rw [Real.dist_eq,abs_lt] at hi ⊢
  have hb := per_site (h i) hq
  constructor <;> linarith

theorem rho_of_local {Q : ℕ → Measure Ω} {R : Measure Ω}
    (g : StationaryBits (R.map encode)) (h : ∀ i, StationaryBits ((Q i).map encode))
    (hc : ∀ E : Set Ω, IsClopen E →
       Tendsto (fun i => (Q i).real E) atTop (𝓝 (R.real E))) :
    Tendsto (fun i => rho ((Q i).map encode)) atTop (𝓝 (rho (R.map encode))) := by
  apply rho_of_means g h
  intro q
  let _ := g.pr
  let _ : ∀ i, IsProbabilityMeasure ((Q i).map encode) := fun i => (h i).pr
  simp_rw [mean_formula,local_bits]
  exact tendsto_finsetSum _ fun T _ => (hc _ (read_clopen _ T)).mul_const _

open Mimics.Thin
variable {M L t : ℕ → ℕ} {a p : ℝ}

theorem periodic_bits {m l r : ℕ} (hm : 0 < m) (hl : l ≤ m) (ht : r ≤ l) :
    StationaryBits ((law hm l r).map encode) :=
  of_bits (law_prob hm hl ht) (law_stationary hm hl ht 1)

theorem periodic_limit (h : Scheme M L t a p) {R : Measure Ω} (g : Retained a p R)
    (hs : R.map (move 1) = R) :
    Tendsto (fun i => rho ((law (h.pos i) (L i) (t i)).map encode)) atTop
      (𝓝 (rho (R.map encode))) :=
  rho_of_local (of_bits g.1 hs) (fun i => periodic_bits (h.pos i) (h.col i) (h.sub i))
    (fun _ he => pattern_limit h g he)

end Mimics.Frequency

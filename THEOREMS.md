# From the manuscript to Lean

Each row links a numbered statement to its primary declaration. The [full table](verification/Named15.tsv) includes the statement digest, source line and proof identifiers. Page numbers refer to the [52-page manuscript](paper/Lattice_Mimics_Paper_I_v1.0.1.pdf).

| Statement | Page | Lean proof |
| --- | ---: | --- |
| [Theorem A](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L162-L172) | 2 | [Mimics.theorem_A](Mimics/TheoremA.lean#L64) |
| [Theorem B](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L192-L200) | 3 | [Mimics.theorem_B](Mimics/TheoremB.lean#L11) |
| [Theorem C](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L202-L212) | 3 | [Mimics.theorem_C_dyadic](Mimics/DyadicEndpoint.lean#L93) |
| [Lemma 2.1](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L595-L604) | 7 | [Mimics.Frequency.lemma_2_1](Mimics/OddFrequency.lean#L62) |
| [Lemma 2.2](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L665-L678) | 8 | [Mimics.lemma_2_2](Mimics/UniformTail.lean#L32) |
| [Lemma 3.1](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L760-L772) | 9 | [Mimics.lemma_3_1](Mimics/Lemma31.lean#L38) |
| [Lemma 3.2](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L882-L886) | 11 | [Mimics.lemma_3_2](Mimics/Lemma32.lean#L88) |
| [Proposition 4.1](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L1002-L1012) | 12 | [Mimics.Scalar.proposition_4_1](Mimics/ScalarTransfer.lean#L45) |
| [Example 4.2](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L1080-L1092) | 13 | [Mimics.Scalar.example_4_2](Mimics/SlackExample.lean#L16) |
| [Lemma 4.3](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L1100-L1110) | 13 | [Mimics.Scalar.lemma_4_3](Mimics/ArcCounts.lean#L73) |
| [Lemma 5.1](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L1243-L1252) | 16 | [Mimics.Quad.lemma_5_1](Mimics/QuadLabels.lean#L85) |
| [Lemma 5.2](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L1319-L1322) | 17 | [Mimics.Quad.lemma_5_2](Mimics/GoodTargets.lean#L67) |
| [Proposition 6.1](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L1610-L1627) | 21 | [Mimics.Endpoint.proposition_6_1_index_dyadic](Mimics/DyadicEndpoint.lean#L58) |
| [Lemma 6.2](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L1652-L1660) | 21 | [Mimics.Pattern.lemma_6_2](Mimics/MarkedIdentity.lean#L40) |
| [Lemma 6.3](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L1703-L1716) | 22 | [Mimics.Pattern.lemma_6_3](Mimics/ResidueSharp.lean#L72) |
| [Lemma 6.4](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L1812-L1816) | 24 | [Mimics.Pattern.lemma_6_4](Mimics/WindowError.lean#L77) |
| [Lemma 6.5](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L2104-L2108) | 28 | [Mimics.Pattern.lemma_6_5](Mimics/CommonFixed.lean#L14) |
| [Lemma 7.1](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L2193-L2221) | 29 | [Mimics.Cuts.lemma_7_1](Mimics/CutSelection.lean#L59) |
| [Lemma 7.2](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L2320-L2328) | 30 | [Mimics.Cuts.lemma_7_2_centered](Mimics/CenteredStock.lean#L74) |
| [Lemma 7.3](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L2506-L2515) | 33 | [Mimics.Cuts.lemma_7_3](Mimics/CutFluctuation.lean#L16) |
| [Lemma 8.1](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L2807-L2823) | 37 | [Mimics.Endpoint.lemma_8_1](Mimics/Balayage.lean#L34) |
| [Lemma 8.2](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L2964-L2978) | 39 | [Mimics.Endpoint.lemma_8_2_dyadic](Mimics/Lemma82Dyadic.lean#L23) |
| [Corollary 8.3](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L3287-L3304) | 43 | [Mimics.Stability.corollary_8_3](Mimics/Corollary83.lean#L48) |
| [Proposition 9.1](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L3387-L3394) | 45 | [Mimics.Coupling.proposition_9_1_strong](Mimics/CountMarginal.lean#L56) |
| [Proposition 9.2](paper/Lattice_Mimics_Paper_I_v1.0.1.tex#L3584-L3588) | 48 | [Mimics.HalfTest.proposition_9_2](Mimics/KStationary.lean#L40) |

## Reading the proof paths

The index form of Proposition 6.1 and its physical version share the same masks. Theorem C uses the physical version. The centered-coordinate result in Lemma 7.2 and the sharp variation calculation have separate proofs. The combined classification does not depend on every auxiliary result.

[Centered coordinates](Mimics/CenteredStock.lean) · [Dyadic gain](Mimics/Lemma82Dyadic.lean) · [Rounding](Mimics/PaperRounding.lean) · [Count marginal](Mimics/CountMarginal.lean) · [Dependency membership](verification/membership.tsv)

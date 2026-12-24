# Sharp Ptolemaic and CAT(0) Metric Bounds on the Regular Icosahedron and Classification of All 20 Equilateral Triangle Maximizers

Companion zero-float exact rational verifier, certificates, and LaTeX manuscript establishing $\kappa(\mathrm{Ico}) = \kappa_P(\mathrm{Ico}) = 81/4 = 20.25 > 20 = \mathrm{MaxCut}(\mathrm{Ico})$ on the regular icosahedron, completing the Platonic dual pair with [`dodecahedron-ptolemaic-cat0`](https://github.com/Aargau/dodecahedron-ptolemaic-cat0).

- **Author:** Justin Bronder ([Corabo Inc.](https://bronder.dev), ORCID: [0009-0006-0452-8314](https://orcid.org/0009-0006-0452-8314))
- **Manuscript:** [`paper/icosahedron_ptolemaic_cat0.pdf`](paper/icosahedron_ptolemaic_cat0.pdf) ([`paper/icosahedron_ptolemaic_cat0.tex`](paper/icosahedron_ptolemaic_cat0.tex))
- **Standalone Verifier:** [`verifier/verify_icosahedron_exact.py`](verifier/verify_icosahedron_exact.py) (Python >= 3.10 standard library only, zero floats enforced via `ast.parse`)
- **Certificates:** [`verifier/certificates/`](verifier/certificates/) (`14` degree-2 $S_3$ Voronoi-strip JSON certificates covering $Y_1 \in [1/4, 13/2]$ + `1` degree-3 $I_h$ localizing-SOS & copositive-RLT complement JSON certificate on $\Omega_{13/2}$)
- **License:** Apache-2.0

## Main Results

Let $\mathrm{Ico} = (V, E)$ be the regular icosahedron ($12$ vertices, $30$ edges, $20$ triangular faces, $\alpha(\mathrm{Ico}) = 3$, $\mathrm{MaxCut}(\mathrm{Ico}) = 20$, $\kappa_m(\mathrm{Ico}) = 21$, $|\mathrm{Aut}(\mathrm{Ico})| = 120$). For any $12$-point pseudometric $d$ on $V$, let $F(d) := \sum_{\{u, v\} \in E} d_{uv}$ and $\mathcal{C}(d) := 4 \max_{\mu \in \Delta_{11}} \sum_{i < j} \mu_i \mu_j d_{ij}$.

1. **Sharp Ptolemaic & $\mathrm{CAT}(0)$ Bound and $20$-Maximizer Rigidity (Theorem 1.1):** Sharpening Garman's Bruhat–Tits $\mathrm{CN}_4$ upper bound $\kappa(\mathrm{Ico}) \le 2099/100$, for every Ptolemaic (and hence every $\mathrm{CAT}(0)$) pseudometric $d$ on $V$ with $\mathcal{C}(d) \le 1$,

   $$F(d) \le \frac{81}{4} = 20.25,$$

   with equality $F(d) = 81/4$ if and only if $d \in \{d_1, \dots, d_{20}\}$ is one of the $20$ equilateral-triangle $4 \mid 4 \mid 4$ pseudometrics placing three $4$-vertex blocks (each inducing a single internal edge and $9$ cross-edges to each other block) at the vertices of an equilateral triangle of side $3/4$ in $\mathbb{R}^2$. In particular,

   $$20 = \mathrm{MaxCut}(\mathrm{Ico}) < \kappa(\mathrm{Ico}) = \kappa_P(\mathrm{Ico}) = \frac{81}{4} < 21 = \kappa_m(\mathrm{Ico}).$$

2. **Quantitative $\ell_2$ Stability (Theorem 1.2):** Set $\delta_0 := 1/1000$. For every Ptolemaic pseudometric $d$ on $V$ with $\mathcal{C}(d) \le 1$, whenever $\delta := 81/4 - F(d) \le \delta_0 = 1/1000$, there is a unique $m \in \{1, \dots, 20\}$ (simultaneously the unique nearest $4 \mid 4 \mid 4$ maximizer in $\ell_2$) satisfying

   $$\|d - d_m\|_2^2 \le 1750\,\delta \qquad (\text{and } \|d - d_m\|_2^2 \le 653\,\delta \text{ for } \delta \le 1/1000).$$

3. **Conditional Graph-Tensor Asymptotic Rank Bounds (Corollary 1.3):** Unconditionally, for every field $\mathbb{F}$ and integer $n \ge 2$, $\max(n^{20}, n^{9 \omega_{\mathbb{F}}}) \le \widetilde{\mathrm{R}}_{\mathbb{F}}(\mathsf{GT}_n(\mathrm{Ico}))$ via $6 \mid 6$ cut flattening and rank-$1$ covector contraction $e_1^* \otimes e_1^*$ of the three internal block wires to $\langle n^9, n^9, n^9 \rangle \cong \langle n, n, n \rangle^{\otimes 9}$. Conditionally on recent graph-tensor spectral-duality preprints, $\widetilde{\mathrm{R}}_{\mathbb{F}}(\mathsf{GT}_n(\mathrm{Ico})) \le n^{81/4}$.

| Subdomain | Proof and certificate method | Certified conclusion |
| :--- | :--- | :--- |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [0, 1/4]\}$ | Analytic $\mathrm{MET}_4 = \mathrm{CUT}_4$ identity + centered $4$-point Ptolemy | $F(d) \le 81/4 - \frac{1781}{104976} Y_1$ (or $\le \frac{13115}{648}$); equality iff $d = d_1$; $\|d - d_1\|_2^2 \le 1750\,\delta$ ($\delta < 7/648$) |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [1/4, 7/10]\}$ | $S_3$ degree-$2$ SOS + $3$--$12$-pt COP (`strip_deg2_01_0p25_0p70.json`) | $F(d) \le U_1 < 20.237702 < 20.249$ |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [7/10, 7/5]\}$ | $S_3$ degree-$2$ SOS + $[0,1]^{66}$ repair (`strip_deg2_02_0p70_1p40.json`) | $F(d) \le U_2 < 20.183064 < 20.249$ |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [7/5, 11/5]\}$ | $S_3$ degree-$2$ SOS + $[0,1]^{66}$ repair (`strip_deg2_03_1p40_2p20.json`) | $F(d) \le U_3 < 20.164257 < 20.249$ |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [11/5, 14/5]\}$ | $S_3$ degree-$2$ SOS + $[0,1]^{66}$ repair (`strip_deg2_04_2p20_2p80.json`) | $F(d) \le U_4 < 20.205167 < 20.249$ |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [14/5, 3]\}$ | $S_3$ degree-$2$ SOS + $[0,1]^{66}$ repair (`strip_deg2_05_2p80_3p00.json`) | $F(d) \le U_5 < 20.210727 < 20.249$ |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [3, 63/20]\}$ | $S_3$ degree-$2$ SOS + $[0,1]^{66}$ repair (`strip_deg2_06_3p00_3p15.json`) | $F(d) \le U_6 < 20.234527 < 20.249$ |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [63/20, 7/2]\}$ | $S_3$ degree-$2$ SOS + $12$-pt QP-COP (`strip_deg2_07_3p15_3p50.json`) | $F(d) \le U_7 < 20.206650 < 20.249$ |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [7/2, 4]\}$ | $S_3$ degree-$2$ SOS + $12$-pt QP-COP (`strip_deg2_08_3p50_4p00.json`) | $20 \le U_8 < 20.234414 < 20.249$ |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [4, 9/2]\}$ | $S_3$ degree-$2$ SOS + $12$-pt QP-COP (`strip_deg2_09_4p00_4p50.json`) | $20 \le U_9 < 20.220833 < 20.249$ |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [9/2, 5]\}$ | $S_3$ degree-$2$ SOS + $12$-pt QP-COP (`strip_deg2_10_4p50_5p00.json`) | $F(d) \le U_{10} < 20.224162 < 20.249$ |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [5, 11/2]\}$ | $S_3$ degree-$2$ SOS + $12$-pt QP-COP (`strip_deg2_11_5p00_5p50.json`) | $F(d) \le U_{11} < 20.234174 < 20.249$ |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [11/2, 6]\}$ | $S_3$ degree-$2$ SOS + $12$-pt QP-COP (`strip_deg2_12_5p50_6p00.json`) | $F(d) \le U_{12} < 20.243082 < 20.249$ |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [6, 25/4]\}$ | $S_3$ degree-$2$ SOS + $12$-pt QP-COP (`strip_deg2_13_6p00_6p25.json`) | $F(d) \le U_{13} < 20.241186 < 20.249$ |
| $\mathcal{V}_1 \cap \{Y_1(d) \in [25/4, 13/2]\}$ | $S_3$ degree-$2$ SOS + $12$-pt QP-COP (`strip_deg2_14_6p25_6p50.json`) | $F(d) \le U_{14} < 20.241842 < 20.249$ |
| $\Omega_{13/2} := \bigcap_{m=1}^{20} \{Y_m(d) \ge 13/2\}$ | $I_h$ degree-$3$ localizing-SOS + QP-COP (`complement_ih_deg3.json`) | $18 \le U_{\mathrm{comp}} < 20.239561 < 20.249$ |

## Quick Verification

Requires only Python >= 3.10 (zero third-party packages):

```bash
python -I -B -S verifier/verify_icosahedron_exact.py --selftest
```

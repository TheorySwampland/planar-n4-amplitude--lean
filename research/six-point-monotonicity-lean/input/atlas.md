# 38. All-loop complete monotonicity of the six-point MHV amplitude

[Main comparison table](https://github.com/yuriever/theoretical-physics-research-atlas/blob/c239c9dc470205da00724fa3d3b5600855714993/research/hep-th-open-problems-significance-2026-09-28.md#problem-38) · [Review record](https://github.com/yuriever/theoretical-physics-research-atlas/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/a-grade-review-2026-09-29.md)

Current significance reviewed 2026-10-08; [full review](https://github.com/yuriever/theoretical-physics-research-atlas/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/full-current-significance-review-2026-10-08.md#problem-38).

Stable problem ID: 38. Reviewed 2026-09-29. **Well-posedness: Pass after clarification. Precision: A. Open status: Supported open.**

**Specified proposition.** In formal perturbation theory for planar four-dimensional \(\mathcal N=4\) SYM, use the six-gluon MHV BDS-like normalized amplitude
\[
\mathcal E(u,v,w;a)=\exp\!\left[R_6(u,v,w;a)-\frac{\gamma_K(a)}8Y(u,v,w)\right]
=1+\sum_{L\ge1}a^L\mathcal E^{(L)}(u,v,w),
\]
\[
a=\frac{g_{\mathrm{YM}}^2N_c}{8\pi^2},\qquad
Y=\sum_{x\in\{u,v,w\}}\left[\operatorname{Li}_2(1-x)+\tfrac12\log^2x\right].
\]
Here \(R_6\) is the conventional BDS remainder, with vanishing adjacent-collinear limit, and \(\gamma_K(a)=4a-4\zeta_2a^2+\cdots\) is the cusp anomalous dimension in this coupling convention. These are the finite-ratio conventions of Dixon–von Hippel–McLeod–Trnka, 1611.08325v2, equations (6.7)–(6.8), with no further coupling-dependent finite factor. Use the real Euclidean branch. For every \(L\ge1\), every \(i,j,k\in\mathbb Z_{\ge0}\), and every point in
\[
P=\{u,v,w>0:\ u+v+w<1,\ (1-u-v-w)^2>4uvw\},
\]
prove
\[
(-1)^{L+i+j+k}\partial_u^i\partial_v^j\partial_w^k\mathcal E^{(L)}(u,v,w)\ge0.
\]
Smoothness on \(P\) sufficient for all displayed derivatives is included in the conclusion; no convergence of the sum over loop order is required.

**Precision A.** The finite perturbative quantity, normalization, coupling, real branch, open domain and coefficientwise mixed-derivative quantifiers are fixed. The source's BDS remainder convention rules out additive loop-dependent constants or further cosmic normalization that might change the claim. Existence of these perturbative coefficients does not require construction of a nonperturbative QFT. The chosen positive-twistor domain corrects a disclosed sign discrepancy in the later conjecture statements.

**Scope: candidate formalization / subproblem.** A specified integrated-amplitude positivity claim. This involves actual amplitude functions, distinct from the heptagon symbol-ansatz uniqueness problem and the antipodal amplitude/form-factor equality.

**Existing baseline.** As of **2026-10-08**, the direct baseline remains authors' low-loop analytical claims and sampled three-/four-loop evidence. Raman's March 2026 account still presents the higher-loop statement as conjectural. New monotonicity/Stieltjes approximation methods concern specified finite scalar integrals; their properties do not automatically survive the sums and infrared subtractions defining this amplitude. The original audit's domain and two-loop integral-sign caveats remain. No exact all-loop resolution was located. [Henn–Raman, §4, equations (26)–(32)](https://arxiv.org/html/2407.05755v3); [Raman, §3.6](https://arxiv.org/html/2603.28454v1#S3.SS6); [Ditsch–Henn–Raman, §§2.4 and 3.3–3.5](https://arxiv.org/html/2512.18499v2).

**Pure theoretical physics: Tier 2, lower.** Establishes exact derivative-sign constraints at every perturbative order for an independently defined integrated amplitude. The remaining advance concerns physical functions after infrared subtraction, and is stronger than a uniqueness theorem within a proposed ansatz.

**Mathematics: Tier 2, lower.** Proves complete monotonicity uniformly in perturbative order and all mixed derivatives for a concrete multivariate family. Existing results for individual scalar integrals do not supply this normalized-amplitude theorem.

**Cross-field contribution.** Connects positive amplitude kinematics with analytic sign constraints beyond the integrand and symbol levels.

**Limits.** Fixed multiplicity, helicity and kinematic region; no finite-coupling convergence claim. The result does not construct a dual amplituhedron or automatically imply a global positive Laplace representation: the bounded domain does not meet the hypotheses of the full-cone Bernstein–Choquet theorem. Do not replace \(\mathcal E\) by its logarithm, the ordinary remainder, or another normalization.

**Plausible range and confidence.** Physics: Tier 3 upper–Tier 2 lower, medium. Mathematics: Tier 3 upper–Tier 2 lower, medium.

## Well-posedness and open-status check

**Original audit: PASS for the corrected proposition; evidence wording REPAIRABLE; grade A retained.** The earlier dossier already chose an explicit kinematic domain and disclosed that it differs from the literal later printings. The present clarification additionally pins the BDS remainder's additive convention and excludes further finite normalization factors. The amplitude is a fixed formal perturbative ratio: neither a bootstrap ansatz nor a finite-coupling resummation defines it. Independent partial derivatives in three variables, including mixed derivatives of every order, are required. Smoothness on the domain belongs to the claimed conclusion.

Dixon et al. 1611.08325v2 §6.2, equations (6.7)–(6.8), fix the exponential and Y. The BDS remainder and cusp conventions can also be located in 1111.1704v2 §6.1, equations (6.2)–(6.6). The coupling used here satisfies a=2g_HR², so coefficients differ from Henn–Raman's by the positive factor 2^-L; this does not alter any derivative sign. The tree-level constant is explicitly one. Replacing E by its logarithm, by the ordinary remainder, or by a cosmically normalized ratio is a different claim.

**The domain discrepancy is real.** Positive twistors give Delta>0 in 1611.08325v2 §2.1 equation (2.9). Henn–Raman equation (26) and Raman equation (131) instead print Delta<0. Direct substitution yields Delta(x,x,x)=(1-x)²(1-4x): their printed domain selects 1/4<x<1/3, disjoint from their stated/plotted interval 0<x<1/4. Keeping the explicitly corrected positive-twistor region is defensible, but it remains a disclosed candidate formalization rather than a verbatim transcription.

**New baseline qualification.** Henn–Raman equation (32), checked in PDF and HTML, writes a plus integral from 0 to w for Omega^(2), while saying its integrand H6 is completely monotone. That would make the w derivative nonnegative. The cited original source 1111.1704v2 §4.1 instead has d_w Omega^(2)=-Phi6 and a minus integral. Restoring that sign alone does not prove every mixed derivative of the difference. Therefore state that the authors report the two-loop proof, not that this audit certified it. This discrepancy is not a counterexample to the amplitude conjecture; deciding whether the claimed proof has a complete alternative justification requires separate work.

**Status: supported-open, checked 2026-09-29.** Fresh searches combined “complete monotonicity” with “six-particle,” “BDS,” the source identifier and 2026, plus “six-gluon monotonicity conjecture proof.” No all-loop proof/refutation was located. The latest directly verified account, Raman's March 2026 review, still treats higher loops as evidence, with sampled derivatives only through order two. Unpublished or unindexed work after that review remains a search gap. The current significance assessment is recorded in the [2026-10-08 full review](https://github.com/yuriever/theoretical-physics-research-atlas/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/full-current-significance-review-2026-10-08.md#problem-38). The evidence caveat concerns the reported low-loop proof baseline; this significance review does not certify that proof or change the proposition's precision.

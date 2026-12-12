# Two-loop proof map

[中文](proof.md) · [Direct manuscript](../input/direct/two-loop.md) · [Statement](../input/TwoLoop.lean) · [Solution](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Solution.lean)

## Result

Let $E$ denote `TwoLoop.coefficient` in the fixed Atlas normalization. The domain is

$$
P=\{(u,v,w)\mid u,v,w>0,\ u+v+w<1,\ (1-u-v-w)^2>4uvw\}.
$$

On $P$, `coefficient_smooth` gives $C^\infty$ regularity, `coefficient_gt` gives $E>\pi^4/72$, and `strict_mixed` proves

$$
(-1)^{i+j+k}\partial_u^i\partial_v^j\partial_w^k E>0
\qquad(i,j,k\in\mathbb N,\ i+j+k>0).
$$

`two_loop_complete_monotonicity` has the exact Atlas type, including order zero, the weak inequality, and the exponent $2+i+j+k$. The innermost derivative is in $w$, followed by $v$ and then $u$. Equal coordinate values occupy distinct slots. The proof determines the integration constants and the integral representation from the prescribed real formula.

The separate [one-loop proof](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/OneLoop/Solution.lean) concerns $-Y/2$. Derivatives involving two or three distinct coordinates vanish there. The two-loop proof uses common calculus lemmas and does not invoke the one-loop theorem. There is no induction in loop order.

## Correspondence

In the table, source lines refer to revision `8ccffb30` of the [direct manuscript](../input/direct/two-loop.md). Names are relative to [the two-loop namespace](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/). In particular `rho` denotes $\sqrt{uvw}$, `chi` denotes $C=(1-u-v-w)/(2\sqrt{uvw})$, and `mu u v w` denotes $m_u=\log(u/\sqrt{uvw})$. The implementation uses $t=\operatorname{arcosh} C$.

| Source | Lean file and main declaration | What it establishes |
| --- | --- | --- |
| §1, lines 23–34 | `Region`, `Reg.chi_gt`, `reg_of_chi_gt`, `Reg.cosh_mu`, `isOpen_positiveRegion` | The discriminant test is equivalent to $C>1$ for positive coordinates. Each coordinate can vary locally in the region. |
| §1, lines 29–36 | `ScalarBase`, `polylog_hasDerivAt_zero`, `yTerm_hasDerivAt_one`, `polylog_two_add_div_sub_one`, `yTerm_eq_neg_polylog` | Real Landen identity and the removable derivative values 1 at the polylogarithm base point and $-1$ at the normalization endpoint |
| §1, lines 37–45 | `RootBranch`, `Reg.root_pair`, `Reg.j_eq` | The scaled roots are $-e^{m_x\mp t}$ and $J=t$ on this branch. |
| (1), lines 47–67 | `Mass`, `mass_integral`, `mass_nonneg`, `Root.lean`, `coefficient_eq`, `RootSign.lean`, `coefficient_gt` | Orientation of the integral for negative $m$, cancellation of the two squares, and the full additive constant |
| (2), lines 71–88 | `Bound`, `major_integrable`, `phi_bound`, `KernelBound`, `jetTerm_integrable`, `extra_zero`, `Kernel.value_deriv`, `jet_hasDerivAt` | Locally dominated differentiation for every fixed order when $0<u<1$ and $v,w>0$. This range suffices for all rotations on $P$. |
| (3), lines 90–109 | `Density`, `densityA_divergence`, `Average`, `integral_densityA`, `Flux`, `fluxA`, `Identification`, `transport` | $(V+v-w)\Phi=L(u)\log(v/w)$ on $P$ |
| (4), lines 113–119 | `MomentFermi`, `Fermi.first_moment`, `Moment`, `moment_tendsto`, `fullMoment_eq` | Translation on finite intervals, convergence at infinity and the first Fermi moment $\pi^2/12$ |
| (5), lines 121–155 | `FlowPath`, `Trajectory.exists_of_pos`, `Trajectory.chi_eq`, `Trajectory.mu_eq`, `Trajectory.limMuV`, `Trajectory.limMuW`, `Flow`, `phi_identification_of_flow`, `Identification`, `phi_identification` | A conserved difference and its limit at $u,v\to0$, $w\to1$. The final result requires only membership in $P$. It yields `phi_rotate` and `jet_rotate`. |
| (6), lines 159–175 | `mass_hasDerivAt`, `GradientCoordinate`, `Reg.chi_deriv`, `Reg.mu_cube`, `Gradient`, `gradient_moment`, `gradient_of_identification`, `Partial`, `coefficient_gradient` | Differentiate on a neighborhood, then substitute the proved value of (5) at the point. |
| Pure derivatives, lines 177–183 | `ScalarSlope`, `signed_dslope_endpoint`, `Scalar`, `signed_scalarTerm`, `Support`, `pure_sign` | One-dimensional signs from a Taylor remainder and endpoint continuity |
| (7), lines 185–206 | `step_vu_raw`, `step_vu`, `pair_sign` | Eliminate the logarithm with (3) and rotate $w$ into the first slot. Further derivatives vary only $u,v$. |
| (8), lines 208–227 | `densityB_divergence`, `integral_densityB`, `fluxB`, `cross_flux`, `step_wvu`, `triple_sign` | The $w$ derivative of the uneliminated logarithmic expression cancels the second corner contribution. |
| Theorem 1 | `Order`, `steps_axisWord`, `Commute`, `steps_perm`, `Classify`, `strict_mixed_of_three`, `Solution`, `strict_mixed`, `two_loop_complete_monotonicity` | Split each index into zero or successor. Reorder a finite word of signed derivatives to extract one occurrence of every active coordinate. |

## Implementation detail

**Corner flux.** The [rectangular proof](flux.en.md) details the bounds and trace integrals. Write $x=1-a$, $y=1-b$ and $D=wx+vy$. [FluxField](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/FluxField.lean) subtracts the following fields from the two vector fields of the manuscript, respectively.

$$
L(u)\frac{(v,-w)}{D},\qquad L(u)\frac{(x,y)}{D^2}.
$$

Each has zero divergence in the open square. [FluxBound](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/FluxBound.lean) bounds the residual traces by integrable functions, and [FluxTrace](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/FluxTrace.lean) computes the limits. [Rectangle](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Rectangle.lean) first applies the divergence theorem on $[\varepsilon,1-\varepsilon]^2$. Only the combined divergence needs to be integrable on the open square. At the top and right edges, the traces cancel for the first field and vanish for the second. At the two lower endpoints the total contributions are $L(u)\log(v/w)$ and $L(u)/(vw)$, respectively. The proof includes $v=w$.

**Strictness.** The [real-variable argument](derivative.en.md) gives the derivatives and bounds for both kernels. Put $S_n(s)=(-1)^n L^{(n)}(s)$, with $L=\operatorname{dslope}(\log,1)$. [KernelSlope](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/KernelSlope.lean) proves on $0<s<1$ that

$$
(1-s)S_{n+1}(s)+(n+1)S_n(s)=n!/s^{n+1}.
$$

The inherited `signed_log_slope` gives $S_n\ge0$. An interior zero would be a local minimum and force $S_{n+1}=0$, contradicting the recurrence. [KernelPositive](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/KernelPositive.lean) thus obtains `jet_pos` and `extra_pos`. The signs are absorbed into `jet`. The function `extra` uses $(1-a)(1-b)L(uab)/N^2$.

**One-variable part.** For $g_n(x)=\operatorname{Li}_n(1-x^{-1})$ one has $g_1=\log$ and $g_{n+1}'(x)=x^{-1}\operatorname{dslope}(g_n,1)(x)$. Apply Taylor's theorem for $x<y<1$, then take $y\uparrow1$. Only continuity at 1 is needed. This avoids evaluating a power series at $|1-1/x|\ge1$. The product rule in [Alternating](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Alternating.lean) retains the set of axes on which further differentiation is allowed.

## Scope

The starting point is the given GSVV expression with the BDS-like normalization. Identification with a physical amplitude, the [double-pentagon representation](../input/direct/identification.md), the [Wilson-loop reduction](../input/direct/wilson.md), continuation across the discriminant, and predictions at three or more loops are outside the Lean conclusion. The [project guide](../output/README.md) gives the verification procedure and source attribution.

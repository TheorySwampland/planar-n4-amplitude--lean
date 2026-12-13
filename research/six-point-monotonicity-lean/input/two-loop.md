# Two-loop complete monotonicity

## Result

The specified coefficient \(\mathcal E^{(2)}\), in the problem's coupling \(a\), is completely monotone on the larger open simplex

\[
S=\{u,v,w>0:u+v+w<1\}.
\]

In fact every signed derivative of positive total order has the required sign throughout \((0,1)^3\). The value itself is not positive throughout that cube: \(\mathcal E^{(2)}(1,1,1)=-5\zeta_4/2\).

This note supplies a full derivation using established exact two-loop identities. The result is pending independent review. It resolves the two-loop gap identified in the input audit; it does not settle the all-loop proposition.

## Source and convention

The amplitude coefficient is defined by the authoritative problem statement, with no further finite normalization. The following primary identities are used.

* Dixon–Drummond–Henn, [arXiv:1111.1704v2](https://arxiv.org/abs/1111.1704v2), section 4: \(\partial_w\Omega^{(2)}=-\Phi_6\); the two-loop remainder decomposition into three double pentagons and a rational-symbol part. Source labels are `dwO2=Phi6`, `remaindernewrepresentation`, `R62ratdef`, and `rudef`.
* Drummond–Henn–Trnka, [arXiv:1010.3679v2](https://arxiv.org/abs/1010.3679v2), section 4.3: the homogeneous second-order equation for \(\Omega^{(2)}\), source label `homOmega`.
* Dixon–Drummond–Henn, [arXiv:1104.2787v1](https://arxiv.org/abs/1104.2787v1), equations (7)–(8): the Feynman parameter representation of the scalar six-dimensional hexagon \(\Phi_6\), source labels `phi-feynman` and `phi-feynman2`.
* Caron-Huot–Dixon–von Hippel–McLeod–Papathanasiou, [arXiv:1806.01361v2](https://arxiv.org/abs/1806.01361v2), section 4: the exact restrictions of \(\Omega^{(2)}\) to \((1,1,w)\) and \((1,v,1)\), source labels `On11w2` and `Om1v12`.

The author TeX files are preserved in [source](https://github.com/ACACIA0047/planar-n4-amplitude/blob/main/research/six-point-complete-monotonicity/work/two-loop/source/README.md), with version-locked retrieval URLs and SHA-256 hashes.

The scalar hexagon in this note is \(\Phi_6=\widetilde\Phi_6/\sqrt\Delta\), with the normalization in the first and third sources. Its integral is smooth even across \(\Delta=0\). The double pentagon is symmetric in its first two arguments. All identities refer to real Euclidean branches.

## Amplitude decomposition

Write

\[
f(x)=-\operatorname{Li}_2(1-1/x)
=\operatorname{Li}_2(1-x)+\frac12\log^2x,
\qquad Y=f(u)+f(v)+f(w).
\]

Expanding the specified exponential gives

\[
\mathcal E^{(2)}=R_6^{(2)}+\frac{\zeta_2}{2}Y+\frac18Y^2.
\]

The exact remainder decomposition is

\[
R_6^{(2)}=\frac14\sum_{\rm cyc}\Omega^{(2)}
-\frac18Y^2-\frac12\sum_{x\in\{u,v,w\}}r(x)+\frac12\zeta_4,
\]

where

\[
\begin{aligned}
r(x)={}&-\operatorname{Li}_4(x)-\operatorname{Li}_4(1-x)
+\operatorname{Li}_4(1-1/x)-\log x\operatorname{Li}_3(1-1/x)\\
&-\frac16\log^3x\log(1-x)
+\frac14\operatorname{Li}_2^2(1-1/x)+\frac1{12}\log^4x\\
&+\zeta_2[\operatorname{Li}_2(1-x)+\log^2x]+\zeta_3\log x.
\end{aligned}
\]

Consequently

\[
\boxed{\quad
\mathcal E^{(2)}(u,v,w)
=\frac14[\Omega^{(2)}(u,v,w)+\Omega^{(2)}(v,w,u)+\Omega^{(2)}(w,u,v)]
+\widetilde r(u)+\widetilde r(v)+\widetilde r(w),
\quad}
\]

\[
\widetilde r(x)=-\frac12r(x)+\frac{\zeta_2}{2}f(x)+\frac16\zeta_4.
\]

The cancellation of \(Y^2\) is useful: any derivative involving two or more distinct variables eliminates all three univariate terms.

## Univariate term

Set \(z=1-x\) and

\[
A_n(z)=-\operatorname{Li}_n\!\left(-\frac{z}{1-z}\right).
\]

Direct differentiation of the displayed formula for \(r\), followed by the usual dilogarithm and trilogarithm reflection identities, gives

\[
\boxed{
-2\widetilde r'(x)
=\frac{\operatorname{Li}_3(z)+A_3(z)+\frac12A_1(z)\operatorname{Li}_2(z)+\frac1{12}A_1(z)^3}{x z}.
}
\]

Every term in the numerator has a convergent Taylor series with nonnegative coefficients on \(0<z<1\), and has zero constant coefficient. Indeed

\[
A_1(z)=-\log(1-z),\qquad
A_n'(z)=\frac{A_{n-1}(z)}{z(1-z)}\quad(n\ge2).
\]

These identities establish the positive Taylor coefficient property inductively. Dividing by \(z\), multiplying by \((1-z)^{-1}\), and differentiating preserve it. Thus \(-\widetilde r'\) is CM on \((0,1)\). Since \(\widetilde r(1)=2\zeta_4/3>0\), \(\widetilde r\) itself is CM there.

For the later boundary calculation, introduce harmonic polylogarithms with

\[
\omega_0=\frac{dz}{z},\qquad \omega_1=\frac{dz}{1-z},
\qquad H_{a\mathbf b}(z)=\int_0^z\omega_a(t)H_{\mathbf b}(t).
\]

All words below end in \(1\). Their Taylor coefficients are nonnegative for \(0<z<1\). In this notation the same derivative becomes

\[
\frac{d}{dz}\widetilde r(1-z)
=\frac{H_{001}+H_{011}+\frac34H_{101}+\frac34H_{111}}{z(1-z)}.
\]

For example, the Möbius substitution gives
\(A_3=H_{001}+H_{011}+H_{101}+H_{111}\), while the shuffle identities give
\(H_1H_{01}=H_{101}+2H_{011}\) and \(H_1^3=6H_{111}\). These prove the last formula directly from the preceding boxed identity.

## Scalar hexagon kernel

The reduced Feynman representation in equation (8) of arXiv:1104.2787v1 is

\[
\Phi_6(u,v,w)
=\int_{\alpha_3,\alpha_4,\alpha_5\ge0}
\delta(\alpha_3+\alpha_4+\alpha_5-1)
\frac{\log(bc/ad)}{bc-ad}\,d\alpha_3d\alpha_4d\alpha_5,
\]

\[
ad=w\alpha_3\alpha_5,\qquad
b=v\alpha_4+\alpha_5,\qquad c=u\alpha_4+\alpha_3.
\]

Set \(\alpha_3=x/(1+x+y)\), \(\alpha_4=1/(1+x+y)\), and \(\alpha_5=y/(1+x+y)\). The Jacobian contributes \((1+x+y)^{-3}\), whereas \((bc-ad)^{-1}\) contributes \((1+x+y)^2\). Therefore

\[
\Phi_6(u,v,w)
=\int_0^\infty\!\int_0^\infty
\frac{\log((u+x)(v+y)/(wxy))}{(1+x+y)[(u+x)(v+y)-wxy]}\,dx\,dy.
\]

The apparent pole where the two arguments coincide is removable. Now rescale \(x=uX\), \(y=vY\). Define

\[
D=1+uX+vY,\qquad
q=\frac{(1+X)(1+Y)}{XY}>1,
\]

\[
K(X,Y;w)=\frac1{XY}\frac{\log(q/w)}{q-w}
=\frac1{XY}\int_0^\infty\frac{dt}{(q+t)(w+t)}.
\]

The resulting representation is

\[
\boxed{\quad\Phi_6(u,v,w)=\int_0^\infty\!\int_0^\infty\frac{K(X,Y;w)}{D}\,dX\,dY.\quad}
\]

It proves complete monotonicity of \(\Phi_6\) on the entire positive octant. It also gives the identity

\[
\Phi_6+u\Phi_{6,u}+v\Phi_{6,v}=\int\frac{K}{D^2}\,dX\,dY.
\]

Differentiation under these integrals is locally justified at every positive \((u,v,w)\). On a compact set bounded away from zero, the factors \(X/D\), \(Y/D\), and \((w+t)^{-1}\) are bounded by \(u^{-1}\), \(v^{-1}\), and \(w^{-1}\). Every differentiated integrand is therefore dominated, up to a derivative-order-dependent constant, by a finite undifferentiated scalar integral at a fixed smaller positive point. This also proves local smoothness to every order.

## Double-pentagon mixed derivative

The exact differential identities are

\[
\Omega_w^{(2)}=-\Phi_6,
\]

\[
\left[uv\partial_u\partial_v+uw\partial_u\partial_w+vw\partial_v\partial_w-w\partial_w(1-w)\partial_w\right]\Omega^{(2)}=0.
\]

Substituting the first into the second yields

\[
\Omega_{uv}^{(2)}
=\frac{w}{uv}\left[\Phi_6+u\Phi_{6,u}+v\Phi_{6,v}-(1-w)\Phi_{6,w}\right].
\]

Using the preceding kernel gives the positive representation

\[
\boxed{
\Omega_{uv}^{(2)}
=\frac{w}{uv}\int_0^\infty\!\int_0^\infty
\left[\frac{K}{D^2}-(1-w)\frac{K_w}{D}\right]dX\,dY.
}
\]

For fixed \(0<w<1\), both \(K\) and \(-K_w\) are nonnegative, and \(D^{-1}\), \(D^{-2}\), and \((uv)^{-1}\) are CM in \((u,v)\). Products and positive integrals preserve the derivative inequalities. Hence \(\Omega_{uv}^{(2)}\) is CM in \((u,v)\) for all positive \(u,v\).

There are now two cases for every derivative of \(\Omega^{(2)}\) supported on at least two variables.

* If the derivative contains \(\partial_w\), its sign follows from \(\Omega_w^{(2)}=-\Phi_6\) and the complete monotonicity of \(\Phi_6\).
* If it contains no \(\partial_w\), it contains both \(\partial_u\) and \(\partial_v\), and its sign follows from the boxed positive representation.

Thus every signed derivative of \(\Omega^{(2)}\) supported on at least two variables is nonnegative on \((0,1)^3\). Applying this statement to the cyclic amplitude decomposition proves the corresponding inequalities for \(\mathcal E^{(2)}\).

This step repairs the subtraction problem in the previously reported two-loop argument. Simply writing \(\Omega^{(2)}=\Psi^{(2)}-\int_0^w\Phi_6\) would not establish it.

## Pure amplitude derivative

The exact one-dimensional restrictions are

\[
\Omega_a(x):=\Omega^{(2)}(x,1,1)
=H_4(1-1/x)+H_{2,2}(1-1/x)-6\zeta_4,
\]

\[
\Omega_b(x):=\Omega^{(2)}(1,1,x)
=-H_{2,2}(1-x)+2\zeta_2H_2(1-x)-6\zeta_4.
\]

Here an integer \(n\) in an HPL index means \(n-1\) zeros followed by a one. With \(z=1-x\), the substitution \(t=-z/(1-z)\) transforms the integration forms as

\[
\omega_0(t)=\omega_0(z)+\omega_1(z),\qquad
\omega_1(t)=-\omega_1(z).
\]

Consequently

\[
\Omega_a=-H_{0001}-H_{0011}-H_{1001}-H_{1011}-6\zeta_4,
\]

\[
\frac{d\Omega_a}{dz}=-\frac{H_{001}+H_{011}}{z(1-z)},\qquad
\frac{d\Omega_b}{dz}=\frac{-H_{101}+2\zeta_2H_1}{z}.
\]

The full amplitude on this line is

\[
\mathcal E^{(2)}(x,1,1)
=\widetilde r(x)+2\widetilde r(1)+\frac12\Omega_a(x)+\frac14\Omega_b(x).
\]

Combining the last formulas gives

\[
\boxed{
\frac{d}{dz}\mathcal E^{(2)}(1-z,1,1)
=\frac{\frac12(H_{001}+H_{011})+(\frac12+\frac z4)H_{101}+\frac34H_{111}}{z(1-z)}
+\frac{\zeta_2H_1}{2z}.
}
\]

All Taylor coefficients on the right are nonnegative. Apparent factors \(1/z\) are harmless because their numerators vanish at \(z=0\). It follows that

\[
(-1)^n\partial_x^n\mathcal E^{(2)}(x,1,1)\ge0\qquad(n\ge1,\ 0<x<1).
\]

Transport these signs into the cube using the already proved mixed inequalities. For each \(n\ge1\), the function

\[
G_n(u,v,w)=(-1)^n\partial_u^n\mathcal E^{(2)}(u,v,w)
\]

is nonincreasing in \(v\) and in \(w\). Hence

\[
G_n(u,v,w)\ge G_n(u,1,w)\ge G_n(u,1,1)\ge0.
\]

The endpoint values use the smooth Euclidean continuation to \(v=w=1\). Symmetry supplies the same conclusion for pure \(v\) and pure \(w\) derivatives. Every signed derivative of positive total order is therefore nonnegative throughout \((0,1)^3\).

The individual \(\Omega_a\) does not have the desired pure derivative signs. Its contribution must be combined with \(\widetilde r\) before this argument is applied.

## Value on the simplex

The exact value and the first two coefficients on the boundary line are

\[
\mathcal E^{(2)}(1,1,1)=-\frac52\zeta_4,
\]

\[
\mathcal E^{(2)}(1-z,1,1)
=-\frac52\zeta_4+c_1z+c_2z^2+O(z^3),
\]

\[
c_1=\frac{1+\zeta_2}{2},\qquad
c_2=\frac{15}{32}+\frac18\zeta_2.
\]

These coefficients follow directly by expanding the preceding boxed derivative formula through first order in \(z\).

Let \(t_u=1-u\), \(t_v=1-v\), \(t_w=1-w\), and consider the single-variable function

\[
F(s)=\mathcal E^{(2)}(1-st_u,1-st_v,1-st_w),\qquad 0\le s\le1.
\]

Every third-order signed partial derivative has been proved nonnegative on the cube, so \(F'''(s)\ge0\). Finite Taylor expansion with integral remainder therefore gives

\[
\mathcal E^{(2)}(u,v,w)
\ge-\frac52\zeta_4+c_1(t_u+t_v+t_w)+c_2(t_u^2+t_v^2+t_w^2).
\]

The nonnegative mixed quadratic terms were discarded. This is a finite Taylor inequality; no convergence assumption for a multivariate Taylor series is used.

For \((u,v,w)\in S\),

\[
t_u+t_v+t_w>2,\qquad t_u^2+t_v^2+t_w^2>\frac43.
\]

Thus

\[
\boxed{
\mathcal E^{(2)}(u,v,w)
>\frac{13}{8}+\frac76\zeta_2-\frac52\zeta_4
>0.
}
\]

For an elementary exact check of the last sign, \(\zeta_2>3/2\) and \(\zeta_4<11/10\) imply the displayed constant exceeds \(5/8\). The sharper constant is approximately \(0.83828\).

This proves positivity of the value on \(S\), and, combined with the derivative theorem, complete monotonicity of \(\mathcal E^{(2)}\) on \(S\). Since the specified positive-twistor domain \(P\) is contained in \(S\), every two-loop inequality in the problem follows.

## Scope and continuation

The argument uses the exact two-loop decomposition and the special homogeneous equation for a double pentagon. It supplies no analogous positive kernel for the full amplitude at higher loops. The larger simplex result at two loops should not be extrapolated to higher loops without further evidence. The all-loop decision remains open in this exploration.

The useful mechanism to seek at higher loops is a positive representation for mixed derivatives after enough kinematic derivatives have removed subtraction terms, followed by a controlled boundary calculation for the remaining pure derivatives and a finite Taylor lower bound for the value.

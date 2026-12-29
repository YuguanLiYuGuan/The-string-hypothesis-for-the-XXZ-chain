# Comparing the proofs in Chapters 6 and 7

Line numbers refer to manuscript `513ffaa`. Links open the corresponding Lean sources. Internal names such as `lemma_6_4` and `thm_7_1_easyPlane` retain earlier numbering.

## Endpoint counts

[Theorem 6.3(3)](../XXZString/Chapter06/Theorem03DisjointStringsAndCountingMeasures.lean) · `thermal/13b_precision.tex`, lines 317–381

The total number of roots controls the occupied positions. To control vacancies as well, [`crossPhase`](../Proofs/Chapter06/PotentialAndMeasures/Cross.lean#L25) forms $G=PH^*-P^*H$ with $f^*(\xi)=\overline{f(\bar\xi)}$. [`cross_zero`](../Proofs/Chapter06/PotentialAndMeasures/Cross.lean#L67) includes common zeros of $P$ and $H$. The [upper bound](../Proofs/Chapter06/PotentialAndMeasures/Cross.lean#L49) and the [value at a suitable centre](../Proofs/Chapter06/PotentialAndMeasures/Cross.lean#L117) allow [Jensen’s formula](../Proofs/Chapter06/PotentialAndMeasures/Jensen.lean#L62) to bound the count.

The [endpoint lemma](../Proofs/Chapter06/PotentialAndMeasures/Jensen.lean#L94) permits $|\xi_*|\le 2\delta$ and uses radii $3\delta$ and $R/2$. The paper takes $|\xi_*|\le\delta$. Both yield the denominator $\log(R/(6\delta))$. Lean accounts for a possible extra point at zero in [`EndEstimate.small`](../Proofs/Chapter06/PotentialAndMeasures/CountsAtTheEndpoint.lean#L42). The displayed estimate D371 is split across these steps. For each prescribed error, choose $\delta$ sufficiently small and then $L$ sufficiently large, taking the limit in $L$ first. The [proofs for the chain](../Proofs/Chapter06/Endpoints/Tight.lean) supply tightness for the [global limits](../Proofs/Chapter06/Endpoints/Global.lean).

## Lemma 6.5. Comparing two total densities

[Public statements](../XXZString/Chapter06/Lemma05DistinctTotalDensities.lean) · `thermal/13c_distinct.tex`, lines 155–279

For distinct positive indices $j,k$ and real $b,z$, a relation $pT_j+qT_k=0$ on a nonempty open interval forces $p=q=0$. In the easy plane this requires an irrational angle. The Lean statements use $0<\alpha=t/\pi\le 1/2$ after the reduction $(\alpha,b)\mapsto(1-\alpha,-b)$ for $\alpha>1/2$.

### The pole in the variable $X$

Write $F_{ij}=\mathfrak F_{ij}$, $D=u+v$, $d=u+2v$ and $\delta=x+\mathrm i\phi_u-d\eta$. In $F_{v,D}F_{0,d}/(F_{D,d}F_{0,v})$ the two factors with nonzero indices have meromorphic logarithmic derivatives near zero. The issue is cancellation between $F_{0,d}$ and $F_{0,v}$.

Put $W=F_{-1,1}$, $A_m=F_{-1,m}$, $B_m=F_{1,m}$, $f_\pm=f(\delta\pm\eta)$ and $X=e^{b(f_+-f_-)}$. The paper's $c_m^+,c_m^-$ are $A_m/W,B_m/W$. For $m\ge1$ the [definition `Distinct.Impurity.form`](../Proofs/Chapter06/Strings/RatDifferentImpurity.lean#L48) gives the coefficients of

$$
P_m=A_mX+B_m,\qquad Q_m=(\partial_b A_m+(f_+-f_-)A_m)X+\partial_b B_m.
$$

[`Distinct.scalar_split`](../Proofs/Chapter06/Strings/RatDifferentPlucker.lean#L25) and [`Distinct.Impurity.Plucker.split`](../Proofs/Chapter06/Strings/RatDifferentPlucker.lean#L63) express the display on lines 212–216 as two identities with $C=e^{bf_-}/W$,

$$
F_{0,m}=CP_m,\qquad
\partial_bF_{0,m}=C\big[Q_m+(f_- - \partial_bW/W)P_m\big].
$$

The [divided form](../Proofs/Chapter06/Strings/MinorLogarithmicDerivative.lean#L45) uses $c_m^+$ and $c_m^-$, including the derivatives of the common denominator. Where $P_m\ne0$, division and the quotient rule give

$$
\partial_b\log F_{0,m}
=\frac{Q_m}{P_m}+f_- - \frac{\partial_bW}{W}
=\frac{(\partial_b c_m^++f_+c_m^+)X+\partial_b c_m^-+f_-c_m^-}
{c_m^+X+c_m^-}.
$$

The common term $f_- - \partial_bW/W$ cancels in the difference. [`Bridge.Steps.form_stationary`](../Proofs/Chapter06/Bridge/StepsStat.lean#L103) uses the two undivided identities, which remain valid at zeros of $P_m$ wherever $W\ne0$ and the factors are defined.

For $b\ne0$, [`Bridge.Steps.ratio_transc`](../Proofs/Chapter06/Bridge/StepsAngleMinor.lean#L74) proves transcendence in every degree for the irrational chain. Clearing denominators requires only degrees up to two. If $Q_dP_v-P_dQ_v=HP_dP_v$ with $H$ meromorphic at zero, [`Distinct.Form.RegularRatio.stationary`](../Proofs/Chapter06/Strings/RatDifferentCompare.lean#L86) compares coefficients at the root of $P_d$. The [Plücker determinant](../Proofs/Library/ThermodynamicBetheAnsatz/Imp.lean#L393) is

$$
A_dB_v-A_vB_d=-W F_{v,d}\ne0
$$

as a germ for $1\le v<d$. Thus $(\partial_b A_d+(f_+-f_-)A_d)B_d=A_d\partial_b B_d$. Dividing by $A_d B_d$ gives `eq:stationary`.

**At $v=1$**, $A_1=W$ and $B_1=F_{1,1}=0$. The determinant becomes $-WB_d$. [`Imp.Impurity.FF_plus` and `FD_plus`](../Proofs/Library/ThermodynamicBetheAnsatz/Imp.lean#L282) give $F_{0,1}=e^{bf_+}$ and its logarithmic derivative $f_+$. The historical comment in `StepsStat.lean` at line 18 gives the wrong sign for $f$. The formulas above and the proofs use $f_+$. Only $A$ must be a nonzero germ in [`Distinct.Form`](../Proofs/Chapter06/Strings/RatDifferentCompare.lean#L40). No division by $B_1$ occurs.

The irrational proof uses [`Imp.Transc.wronskian`](../Proofs/Library/ThermodynamicBetheAnsatz/Germ.lean#L192) in [`Imp.Impurity.stat_of_log`](../Proofs/Library/ThermodynamicBetheAnsatz/Imp.lean#L548) for the same comparison. [`descend`](../Proofs/Library/ThermodynamicBetheAnsatz/Imp.lean#L606) shifts $\delta$ by $-2\eta$ and applies the $v=1$ case to lower the dimension. At $d=2$, [`stat_two` and `no_log`](../Proofs/Library/ThermodynamicBetheAnsatz/Imp.lean#L726) contradict $\partial_b l_1(0)=4\pi\sin(\pi\alpha)T_1(0)>0$.

### Zero coupling and continuation

At $b=0$, $X=1$. [`Bridge.Steps.residue_plane` and `residue_ne`](../Proofs/Chapter06/Bridge/StepsAngleMinor.lean#L103) give the residue of $\partial_b\log(F_{0,d}/F_{0,v})$ as $\sinh(\eta)(r_v-r_d)$ in the irrational case, where

$$
r_m=\frac{\chi_{m+1}-\chi_{m-1}}{\chi_2\chi_m}
=\begin{cases}1/m & z=0,\\
\tanh(|z|/2)\coth(m|z|/2)&z\ne0.
\end{cases}
$$

[`Distinct.coefficient_lt`](../Proofs/Chapter06/Strings/RatDifferentCharacters.lean#L54) uses $|z|/2$ as its first argument and includes $r_1=1$. [`Imp.Impurity.no_log_zero`](../Proofs/Library/ThermodynamicBetheAnsatz/Imp.lean#L816) compares the two first derivatives directly using `chi_cross` and `chi_cross'` to exclude a continuous extension.

* **Irrational easy plane.** [`Imp.regR_shift` and `isolated_aux`](../Proofs/Chapter06/ThermodynamicBetheAnsatz/DerivativeOfTheImpurityTerm.lean#L158) use strict increase of $u+2v$ and irrationality to keep the earlier row regular at the later endpoint. [`Bridge.ImpZ.impurity`](../Proofs/Chapter06/Bridge/IrrationalAngleTotalDensitiesIndependent.lean#L78) supplies the impurity identities for the chain in `lemma_6_4`.
* **Line and circle.** The [two public proofs](../Proofs/Chapter06/ThermodynamicBetheAnsatz/BoundWithSeparateMassAtInfinity.lean#L126) take `Class44`, `Eq42`, `BddRows` and `Eq43`. The paper uses the later endpoint $(k+2)\eta$ for $j<k$. [`Smooth.LineSol.not_prop`](../Proofs/Library/ThermodynamicBetheAnsatz/Diff.lean#L364) uses the earlier row at $\mathrm ijt$, with $t=1$ or $t=\operatorname{arcosh}\Delta$. Along $x+\mathrm ijt$ as $x\downarrow0$, the continued $Y_j=e^{l_j}$ stays bounded and $|Y_jT_j|$ diverges, while $T_k$ is regular there. [`Smooth.Climb.top_row` and `not_prop`](../Proofs/Library/ThermodynamicBetheAnsatz/Climb.lean#L278) index this row by $j-1$. Separate [`Bridge.Steps.no_log_isotropic` and `no_log_easyAxis`](../Proofs/Chapter06/Bridge/StepsStat.lean#L208) prove the impurity obstruction for $b\ne0$ and $d\ge2$.

## Negative anisotropy

[Proposition 7.1(2)](../XXZString/Chapter07/Proposition01TypicalEigenstatesAndBareEnergy.lean) · `thermal/14_limits.tex`, lines 93–114 and 143–150

For $\Delta\le -1$, the [Hamiltonian transformation](../Proofs/Chapter02/Bridge/Lines.lean#L382) changes the sign of the energy. The [isotropic](../Proofs/Chapter07/Bridge/IsotropicBareEnergyLimit.lean#L49) and [easy-axis](../Proofs/Chapter07/Bridge/IsotropicBareEnergyLimit.lean#L87) proofs compare the transformed energy with the integral at $-\Delta$. This is equivalent to comparing the original energy with the negative of that integral. For $-1<\Delta<0$, [`bare_mirror`](../Proofs/Library/Bridge/StepsEnergyBase.lean#L104) changes the sign of the bare energy under reflection and [`cut_mirror`](../Proofs/Library/Bridge/StepsEnergyBase.lean#L115) preserves the cutoff. The two signs cancel in the [original coordinates](../Proofs/Chapter07/Bridge/IsotropicBareEnergyLimit.lean#L161).

## Lemma 7.2. Cancellation and inversion

[Public statements](../XXZString/Chapter07/Lemma02NearestNeighbourInversion.lean) · `thermal/14o_scattering.tex`, lines 1–119

**Scattering phases.** The derivative in `eq:rawak` is $-F'(x)/(2\pi\mathrm i F(x))$ for a nonvanishing analytic representative $F$ of the quotient. [`Scatter.Reduced`](../Proofs/Library/Chain/ReadScatterBase.lean#L18) requires agreement on a punctured complex neighbourhood. This avoids choosing a branch of the logarithm. [`Scatter.members_kernel` and the six elementary and product identities](../Proofs/Chapter07/Chain/ReadScatter.lean#L36) include $x=0$ with the longer string listed first. The distinction matters for two length-two isotropic strings. [`Scatter.two_two`](../Proofs/Chapter07/Chain/ReadScatter.lean#L94) gives $B_{22}(0)=2a_2(0)+a_4(0)=5/(4\pi)$, whereas direct evaluation of the uncancelled product in Lean gives zero.

In the easy plane $x=t v_{\rm T}$, so each density or convolution kernel in $x$ carries $1/t$ relative to the one in $v_{\rm T}$. [`Raw.rawA_angle`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/ScatX.lean#L30) uses $\phi\in\pi\mathbb Z$, $\theta=\phi+nt\bmod 2\pi$ and the Fourier factor $e^{\mathrm i\kappa x}$. At $\theta=0$ both kernel and transform vanish, including at $x=0$. The [one-sided limits](../Proofs/Library/ThermodynamicBetheAnsatz/GapD8_TerminalTransforms.lean#L104) give opposite Dirac masses. The diagonal mass in $M_{ij}=\sigma_i\delta_{ij}\delta_0+B_{ij}$ is added separately.

**Line and circle.** [`Axis.Bk_rec`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/LeftRecurrenceOnLineOrCircle.lean#L200) and [`s_first`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/LeftRecurrenceOnLineOrCircle.lean#L177) use $C_{ij}=\sum_{l<\min(i,j)}a_{|i-j|+2l+1}$ and $s*B_{ij}=C_{ij}-\delta_{ij}s$. [`Axis.green_line` and `green_circle`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/RightRecurrenceOnLineOrCircle.lean#L340) also give the Fourier formula used in the paper, with real and integer frequencies respectively.

**Easy plane.** The paper invokes the Takahashi–Suzuki convolution identities for irrational angles, takes irrational approximants at rational angles and handles the last row by symmetry. Lean proves the recurrence directly for both cases. [`Plane.IsLen α N`](../Proofs/Library/ThermodynamicBetheAnsatz/PlaneTable.lean#L16) requires $0<\alpha\le1/2$, $d_j>0$ before $N$ and $d_N=0$ at finite termination. The proof takes no Takahashi–Suzuki identity as a hypothesis.

For retained $i\le j$, [`Plane.ft_BR`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/LeftRecurrenceInEasyPlane.lean#L161) gives $\widehat M_{ij}=G_i\widehat a_j$ with $\widehat a_j=\sigma_j S_{A_j}$. [`Plane.Gs`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/MergingArcs.lean#L278) gives the sum of $\cosh(\kappa\gamma_{i,l})$ with weights $1,2,\ldots,2,1$. Its [arc coordinates](../Proofs/Chapter07/ThermodynamicBetheAnsatz/MergingArcs.lean#L65) are $\sigma_i\gamma_{i,l}/\pi$, so the sign drops out of the cosh. For each row with a successor, [`Plane.wron`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/Invert.lean#L190) gives

$$
\widehat a_jG_{j+1}-\widehat a_{j+1}G_j=2\sigma_j C_{c_{j+1}}.
$$

[`Plane.KF_Mh`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/Invert.lean#L346) treats the diagonal and both sides of it, including the final row. Fourier injectivity gives [`Plane.B_rec` and `B_first`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/LeftRecurrenceInEasyPlane.lean#L247), and symmetry gives [`Plane.B_rec_right`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/RightRecurrenceOnLineOrCircle.lean#L364). After separating the diagonal masses these are the three entrywise identities $(I-\mathcal K)M=\Sigma$, $M(I-\mathcal K^{\mathsf T})=\Sigma$ and $s_0*M_{1j}=a_j$. At termination the widths coincide and the signs are opposite, giving [`Plane.Species.a_minus` and `B_minus'`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/NegativeParityScatteringKernel.lean#L270).

## Theorem 7.3. Logarithms and summability

[Public statements](../XXZString/Chapter07/Theorem03BetheTakahashiEquations.lean) · `thermal/14o_scattering.tex`, lines 51–67 and 121–226

For real $b$ and $z\le0$, [`Main.ellP` and `softP`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/EasyPlaneBetheTakahashiEquations.lean#L42) are the real logarithms $\ell_i=\log((T_i-\rho_i)/\rho_i)$ and $R_i=\log(1+e^{-\ell_i})$. Their [line and circle counterparts](../Proofs/Chapter07/ThermodynamicBetheAnsatz/IsotropicBetheTakahashiEquations.lean#L35) are `potL` and `potR`. At termination $\ell_\pm=\pm l_{J_*}-sz/2$, so [`Plane.hE_split`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/ScatL.lean#L49) gives $h_{J_*}=\ell_++R_++R_-$. The reduced occupied density is $\rho_+-\rho_-$. At $t=\pi/2$, [`Plane.B_half` and `example_half`](../Proofs/Library/ThermodynamicBetheAnsatz/Half.lean#L27) prove $B_{ij}=0$, $T_\pm=1/(2\pi\cosh x)$ and $\ell_\pm=\pm2b/\cosh x-z$. The field has the same sign in both equations.

**Two telescoping sums.** Put $r(u,v)=v^2/[u(u+2v)]$ for an ordinary row. [`Plane.RU_log_bound`](../Proofs/Chapter07/Chain/ProofScatteringBound.lean#L14) bounds $|R_j|$ by $C\log(1+r)$ using $1+Cr\le(1+r)^C$ for $C\ge1$. For $u_i=u_0+iv$, [`Plane.sum_log_run`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/ScatX.lean#L503) proves exactly

$$
\sum_{i=0}^{n-1}\log(1+r(u_i,v))=
\log(1+v/u_0)-\log(1+v/u_n).
$$

The [row and run estimates](../Proofs/Chapter07/ThermodynamicBetheAnsatz/RunLogarithms.lean#L28) give the difference of logarithms in the display on lines 196–199 and the bound $C\log(1+v/u_0)$ for a whole run. [`Plane.rates`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/ScatX.lean#L523) gives a bound $C(1+\log(1+v))$ for the run. [`Plane.v_fib`](../Proofs/Library/ThermodynamicBetheAnsatz/GapD8_TerminalTransforms.lean#L205) proves the growth estimate at interchanges.

The proof of [`Plane.summable_L`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/ScatL.lean#L420) uses a second sum that also works across interchanges. With $\psi_j=1/u+1/v+1/(u+v)$ either successor gives $\psi_j-\psi_{j+1}=1/u-1/(u+2v)$. Since $A_j\le1/v$, [`Plane.summable_A_rat`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/ScatL.lean#L372) bounds $A_j r(u,v)$ by half this difference. Together with [`Plane.BR_decay`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/ScatD.lean#L116), $|B_{ij}(x)|\le C_i A_j/\cosh x$ for $j>i$, this gives a summable uniform bound. [`Plane.truncated_limit`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/GapD14_CrossingVanishD.lean#L84) controls the two crossing terms at run ends. [`Plane.hasSum_P`](../Proofs/Chapter07/ThermodynamicBetheAnsatz/ScatL.lean#L612) obtains the pressure sum from finite sums and their boundary terms.

The driving term for $\ell_i$ is $4\pi b g a_i-zn_i$ with $g=1,\sinh t,\sin t$ on the line, circle and easy plane respectively. The forward statements assume the equilibrium equations and give pointwise identities with absolute convergence in $L^1$, $L^\infty$ and $\mathbb R$ for the density, logarithmic and pressure series. The [line and circle](../Proofs/Chapter07/ThermodynamicBetheAnsatz/IsotropicEquivalenceWithNearestNeighbours.lean#L167) and [easy-plane](../Proofs/Chapter07/ThermodynamicBetheAnsatz/EasyPlaneEquivalenceWithNearestNeighbours.lean#L203) converses separate the two equations and hold almost everywhere. They require rowwise integrability, $0<\rho_i<T_i$ almost everywhere and a common essential bound on $|\ell_i-\ell_i^0|$. The line and circle include bounded hole masses on the nearest-neighbour side. The easy plane includes absolute $L^1$ summability on the coupled density side.

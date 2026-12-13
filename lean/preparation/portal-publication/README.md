# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wiseman–Steinberg–Hallaji conjecture on photon-number-resolved coherent-state weak values

## Original statement

    Let $k\ge 0$, and let $A$ and $B$ be passive linear optical transformations on $k+1$ modes, before and after the weak measurement. Prepare a coherent state of complex amplitude $\alpha\ne 0$ in the first mode, with vacuum in every other mode. Weakly measure the photon number in the first mode at the intermediate time. At the final time, post-select on exactly $m$ photons in the first mode and ignore the other modes.
    
    Write $W_m$ for the weak value with this coherent input and $w$ for the weak value with a single photon in the input mode and exactly one photon detected in the final mode. In the single-photon experiment use the same $A$, $B$ and intermediate number observable.
    
    Prove that whenever $m\in\mathbb{N}_0$ has nonzero coherent post-selection probability, the coherent no-count event has nonzero probability. For $m=0$, the difference $W_m-W_0$ is zero. For $m>0$, the single-photon post-selection also has nonzero probability and
    $$W_m-W_0=m w.$$

## Source or original work

    Howard M. Wiseman, Aephraim M. Steinberg and Matin Hallaji. Obtaining a Single-Photon Weak Value from Experiments using a Strong (Many-Photon) Coherent State. AVS Quantum Science 5, 024401 (2023). DOI 10.1116/5.0137579. arXiv:2211.15761v2. Section V, Discussion, printed and PDF p. 6, final paragraph of the main text, sentences beginning “This supports earlier approximate results” and ending “We leave a rigorous proof of this conjecture for future work.”

## Definitions and assumptions

    Use the completed bosonic Fock space of finitely many modes, with unbounded photon occupations. The amplitude maps $A$ and $B$ are complex-linear isometric equivalences, acting on Fock space by passive evolution. The ideal detector acts by $E_m=|m\rangle\langle m|\otimes I$ and the probe couples to $N=n\otimes I$, with $n$ the number operator on the first mode. Let $U_A,U_B$ be the induced Fock evolutions. The complex weak value for an input vector $\psi$ is the ratio in Eq. (2),
    $$\frac{\langle U_B U_A\psi, E_m U_B N U_A\psi\rangle}{\langle U_B U_A\psi, E_m U_B U_A\psi\rangle},$$
    when its denominator is nonzero. The number operator is applied on its square-summable domain.

## Source attribution

Authors: Howard M. Wiseman, Aephraim M. Steinberg, Matin Hallaji

Location: Section V, Discussion, printed and PDF p. 6, final paragraph of the main text, sentences beginning “This supports earlier approximate results” and ending “We leave a rigorous proof of this conjecture for future work.”

Wiseman, Steinberg and Hallaji prove the aggregated click/no-click identity in Theorem 2 and formulate the resolved-count conjecture in Section V. TrureTuring proves the resolved-count identity in D5.S3.Quantum.ResolvedCountWeakValue.result at 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5, including the nonzero-probability conclusions and zero-count case.

Previous manuscript commit: `6ef8f11dfb2f8e7432d67efa4e448c426c5111dd`

## 中文题面

设 $k\ge 0$。在 $k+1$ 个模式上，弱测量前后分别施加无源线性光学变换 $A$ 和 $B$。输入时在第一个模式制备复振幅为 $\alpha\ne 0$ 的相干态，其余模式均处于真空态。在中间时刻弱测量第一个模式的光子数，在最终时刻按第一个模式恰好探测到 $m$ 个光子作后选择，并忽略其余模式。

记 $W_m$ 为上述相干态输入的弱值。把输入改为第一个模式中的单光子，其余模式仍为真空，保留相同的 $A$、$B$ 和中间光子数观测量。记 $w$ 为这个单光子实验中后选择最终时刻的第一个模式恰好探测到一个光子时的弱值。

证明对每个相干态后选择概率非零的 $m\in\mathbb{N}_0$，相干态零计数事件的概率非零。若 $m=0$，则 $W_m-W_0=0$。若 $m>0$，则单光子实验的后选择概率也非零，且
$$W_m-W_0=m w.$$

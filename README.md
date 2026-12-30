# Noise stability and Fourier weight of halfspaces

Shrish Premkrishna · 27 December 2026

[Paper](paper/gap.pdf) · [LaTeX](paper/gap.tex) · [Statements](lean/JointStatement.lean) · [Proofs](lean/JointCheck.lean) · [Claim table](claims.md) · [Build guide](REPLAY.md)

[Gopi, Conjecture 3](https://gopisivakanth.github.io/files/UndergraduateThesis_IITBombay.pdf) asks if every halfspace has noise stability at least $G(r)=(2/\pi)\arcsin r$ on $[0,1]$. We prove strict inequality on two intervals common to every dimension and throughout the interior under a dominant coefficient condition.

On the uniform sign cube take $f(x)=\operatorname{sgn}(a\cdot x-s)$, using the same sign $+1$ or $-1$ on every tie. Write $S_r(f)=\sum_A r^{|A|}\widehat f(A)^2$ and $\beta=\sum_i a_i^4$. A unit normal satisfies $\sum_i a_i^2=1$. A strict homogeneous sign has $s=0$ and $a\cdot x\ne0$ everywhere.

| Result | Hypotheses | Bound proved in Lean |
|---|---|---|
| 1.1, near zero | Unit normal, any threshold | $S_r(f)>G(r)$ for $0<r\le r_1$ with an absolute $r_1>0$ |
| 1.2, gap | Strict homogeneous, unit normal, some $\lvert a_i\rvert\ge\varepsilon>0$ | First-level weight $W(a)\ge2/\pi+c_\varepsilon$ with $c_\varepsilon>0$ depending only on $\varepsilon$ |
| 1.3, weight stability | Strict homogeneous, unit normal | $W(a)\ge2/\pi+c\beta$ with an absolute $c>0$ |
| 1.4, near one half | Any weights, any threshold | $S_r(f)>G(r)$ for $\lvert r-1/2\rvert\le10^{-22}$ |
| 1.4, same closed interval | Strict homogeneous, unit normal | $S_r(f)\ge G(r)+10^{-11}\beta$ |
| 1.5, at one half | Unit normal, zero threshold, ties allowed | $S_{1/2}(f)\ge1/3+\beta/51539607552$ |
| 1.6, dominant coefficient | Strict homogeneous, any scale, $19\sum_j a_j^2\le29a_i^2$ for some $i$ | $S_r(f)\ge G(r)$ on $[0,1]$, strictly on $(0,1)$ |

Theorem 1.6 also gives both comparisons for a function whose odd lift $(x_0,x)\mapsto x_0f(x_0x)$ admits a strict homogeneous representation satisfying the same weight condition.

The [one-half paper](https://github.com/ShrishPremkrishna/halfspace-noise-half/tree/c32ec60ea26d19b53437c354c1252acc3ceaa76b) proves $S_{1/2}(f)\ge1/3+(5/8)^n/6$ for arbitrary affine halfspaces. The [first noise paper](https://github.com/ShrishPremkrishna/halfspace-noise-stability/tree/fc1d8cf31119dade6875449fc20848c3ebf56053) proves strict comparison for unit normals near one and for unit normals with sufficiently small entries throughout $0<r<1$.

**Open here.** Corollary 2.3 leaves intermediate correlations outside the central interval for unit normals with a large entry. Theorem 1.6 also excludes the dominant representations above. The full conjecture and the optimal constant in Theorem 1.3 remain unresolved here. The full conjecture is now proved in [Noise stability of halfspaces at every correlation](https://github.com/ShrishPremkrishna/halfspace-every-correlation), December 29, 2026; the optimal constant stays open. We give no numerical value for $r_1$, $c$ or $c_\varepsilon$.

## Verification

Lean checked all twelve joint targets with only `propext`, `Classical.choice` and `Quot.sound`. On 29 December 2026 the independent checkers nanoda and con-leche accepted the proof of all twelve statements with everything it uses, and con-leche refused the altered statement.

Run `python3 check.py` for exact arithmetic and source checks, and `make pdf` to typeset the paper. [REPLAY.md](REPLAY.md) explains the Lean build, the independent specifications and the two external checkers. The weight argument builds on [Every halfspace has Fourier weight more than 2/π on degrees 0 and 1](https://github.com/ShrishPremkrishna/halfspace-two-over-pi/tree/10e8360b06c85a1f6429d9067019b78d89164671), 27 December 2026. [WEIGHT_REVISION](lean/WEIGHT_REVISION) pins the same commit for the build.

AI systems (Anthropic Claude and OpenAI Codex) found the proofs and wrote the paper, Lean formalization and programs. No person has checked the arguments or the agreement of the text with the Lean statements. The literature search was not exhaustive.

The paper is licensed under [CC BY 4.0](LICENSE-PAPER.txt) and the Lean sources under the [MIT license](lean/LICENSE).

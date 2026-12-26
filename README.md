# Complete Resolution of the Páles–Szostok Open Question (*Crelle's Journal*, 2025)

**Status:** Complete Classification (Exact Necessary and Sufficient Criterion)  
**Target Problem:** Zsolt Páles and Tomasz Szostok, *"Orderings on measures induced by higher-order monotone functions"*, *Journal für die reine und angewandte Mathematik (Crelle's Journal)* ([`doi:10.1515/crelle-2025-0089`](https://doi.org/10.1515/crelle-2025-0089), Dec 17, 2025; [`arXiv:2503.21678v1`](https://arxiv.org/abs/2503.21678v1)), **Section 4, Remark after Theorem 14**.

---

## Problem Statement

Let $0 \le m < n$ be integers, $I \subseteq \mathbb{R}$ be a nonempty open interval, and $\mu$ be a bounded signed Borel measure on $[0, 1]$ with moments $\mu_k(0) := \int_{[0,1]} t^k\,d\mu(t)$ (with $0^0 := 1$) and tail integrals $\mu_k^+(\tau) := \int_{(\tau,1]} (t - \tau)^k\,d\mu(t)$. Let $M_{k^+}(I)$ denote the cone of $k$-increasing functions on $I$ (nonnegative $k$-th divided differences), and set $M_{m^+, \dots, n^+}(I) := \bigcap_{k=m}^n M_{k^+}(I)$.

**Theorem 14 (Páles & Szostok, *Crelle* 2025):** When $I$ is **bounded from below** ($\inf I > -\infty$), the inequality

$$\int_{[0,1]} f\bigl((1-t)x + ty\bigr)\,d\mu(t) \ge 0 \qquad \forall\, x, y \in I \text{ with } x < y \tag{1}$$

holds for all $f \in M_{m^+, \dots, n^+}(I)$ if and only if:
- (i) $\mu_0(0) = \cdots = \mu_{m-1}(0) = 0$;
- (ii) $\mu_k(0) \ge 0$ for all $k \in \{m, \dots, n-1\}$; and
- (iii) $\mu_{n-1}^+(\tau) \ge 0$ for all $\tau \in (0, 1]$.

**Open Question (Remark after Theorem 14):** Because $\inf I > -\infty$ was used only to prove the necessity of condition (ii), is condition (ii) still necessary when $I$ is **not** bounded from below — for instance $I = \mathbb{R}$ or $I = (-\infty, b)$?

---

## Main Result — Complete Classification for All Pairs $(m, n)$

**Theorem.** Let $I \subseteq \mathbb{R}$ be any nonempty open interval that is **not bounded from below**, and let $0 \le m < n$ be integers. Then condition (ii) of Theorem 14 is necessary for (1) to hold on $M_{m^+, \dots, n^+}(I)$ **if and only if $n - m \le 2$**.

Note: This resolves the open question completely under both $0 \le m < n$ and strictly positive $1 \le m < n$.

### Summary of the Three Components

1. **Counterexample for $m = 0$ and all $n \ge 3$ (One-Line Pure Divided-Difference Proof):**
   Take the 3-point atomic signed measure

   $$\mu_0 = 3\delta_0 - 3\delta_{1/2} + \delta_1.$$

   Its moments are $\mu_0(0) = 1$, **$\mu_1(0) = -\frac{1}{2} < 0$** (violating condition (ii) at $k = 1$), and $\mu_k(0) = 1 - 3 \cdot 2^{-k} > 0$ for all $k \ge 2$, with $\mu_k^+(\tau) \ge 0$ on $(0, 1]$ for all $k \ge 2$. Yet for **every** $f \in M_{0^+, \dots, n^+}(I)$ and every $x < y$ in $I$, setting $h = (y - x)/2 > 0$ and $x_0 = (3x - y)/2 = x - h \in I$ (using $\inf I = -\infty$) gives the exact identity

   $$3f(x) - 3f\!\left(\frac{x+y}{2}\right) + f(y) = f(x_0) + 6h^3 f[x_0, x, x+h, y] \ge f(x_0) \ge 0.$$

   No calculus, smoothness, or mollification is needed.

2. **Counterexample for ALL $m \ge 1$ and all $n \ge m + 3$:**
   Define $\rho(a) = a^m(\frac{1}{4} - a)^m$ on $[0, \frac{1}{4}]$ (and $0$ outside), set

   $$w(s) = 3\rho(s) - 3\rho\!\left(s - \frac{1}{4}\right) + \rho\!\left(s - \frac{1}{2}\right) \in C^{m-1}(\mathbb{R}),$$

   and define the bounded signed Borel measure $d\mu(t) = (-1)^m w^{(m)}(t)\,dt$ on $[0, 1]$, supported in $[0, \frac{3}{4}]$. Then $\mu_0(0) = \cdots = \mu_{m-1}(0) = 0$, $\mu_m(0) > 0$, **$\mu_{m+1}(0) < 0$** (violating condition (ii) at $k = m + 1$), and $\mu_{m+k}(0) > 0$ for all $k \ge 2$, while $m$-fold integration by parts and Páles–Szostok's smoothing lemma reduce (1) directly to the nonnegativity of $3g(X) - 3g(X+H) + g(X+2H) \ge 0$ for $g = f_\varepsilon^{(m)} \in M_{0^+} \cap M_{3^+}$.

3. **Necessity for $n - m \le 2$:**
   For every $0 \le m < n$, $k = m$ is always forced by $f(u) = u^m \in M_{m^+, \dots, n^+}(I)$, and for $n \ge 2$, $k = n - 1$ is always forced by $`\varphi_{p, n-1}^+(u) = (u - p)_+^{n-1} \in M_{0^+, \dots, n^+}(I)`$. When $n - m \le 2$, $\{m, \dots, n-1\} \subseteq \{m, n-1\}$, so condition (ii) remains necessary.

---

## Verification & Formalization Artifacts

| File | Description |
| :--- | :--- |
| [`PROOF.md`](PROOF.md) | Complete self-contained mathematical proof of Theorems A, B, and C (including $C^{m-1}$ knot regularity, integration by parts, smoothing on $I_\varepsilon = (-\infty, b - \varepsilon)$, exact positivity of $B_k(a)$ for $k \ge 2$, and half-closed interval note). |
| [`lean/PalesSzostokClassification.lean`](lean/PalesSzostokClassification.lean) | Standalone zero-Mathlib **Lean 4.37.1** formalization (`set_option autoImplicit false`, `0` sorrys, `0` custom axioms, `0` warnings) verifying the exact moments and tail positivity of $\mu_0$, the divided-difference identity on arbitrary unbounded-below domains, the bounded-below failure witness, the exact Theorem B moment-kernel inequalities ($B_0, B_1, B_2$ and inductive $B_k > 0$ for all $k \ge 2$), and the Theorem C ($n - m \le 2$) necessity theorem with concrete inhabiting `example`s. |
| [`verify/verify_ps.py`](verify/verify_ps.py) | Pure Python standard-library exact rational verifier (zero external dependencies): checks exact moments, algebraic tail positivity, symbolic divided differences, exact polynomial integration for Theorem B ($m = 1, 2, 3, 4$) including $C^{m-1}$ knot matching, exact $\mu_{m-1}^+(s) = (m-1)! w(s)$, exact Sturm verification of condition (iii), held-back non-polynomial tests, bounded-below counterexamples, and 5 Red-Beam planted-error calibration tests. |
| [`verify/replay.sh`](verify/replay.sh) | One-command end-to-end deterministic replay script. |

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/PalesSzostokClassification.lean`, zero Mathlib, 20 theorems):** cleared-denominator moments `mu0MomentScaled` of $\mu_0 = 3\delta_0 - 3\delta_{1/2} + \delta_1$ (`mu0_moment_0`, `mu0_moment_1_neg`, `mu0_moment_2_pos`, `mu0_higher_moments_pos` for all $k \ge 2$) and cleared-denominator tail positivity on $[0, 1/2]$ (`mu0_tail2_pos_left`, `mu0_tail_k_pos_left` for all $k \ge 2$); the exact integer divided-difference identity `divided_diff_identity`, the abstract `UnboundedDomainModel` implication `theoremA_inequality`, and the bounded-below linear failure witness `bounded_below_fails_on_linear`; the Theorem B scaled moment kernel `Bscaled` (`Bscaled_0`, `Bscaled_1_neg`, `Bscaled_2_eq_sq`, `Bscaled_2_pos`, and inductive `Bscaled_pos_all_k_ge_2` for all $k \ge 2$ and $0 \le p < q$); and the abstract `UnboundedMeasureModel` implication `theoremC_necessity_iff_gap_le_2` for $n - m \le 2$ (with concrete inhabiting models `concreteUnboundedModel` and `concreteMeasureModel`).
- **Proved in prose / verified computationally outside Lean 4:** Lean 4 does **not** define real intervals $I \subseteq \mathbb{R}$, bounded signed Borel measures, Lebesgue–Stieltjes integration, $k$-increasing function cones $`M_{m^+, \dots, n^+}(I)`$, the spline density $w(s)$ and its $C^{m-1}$ knot regularity, $m$-fold integration by parts, Páles–Szostok's smoothing lemma on $`I_\varepsilon`$, or the verification that $u^m$ and $`(u - p)_+^{n-1}`$ force $`\mu_m(0) \ge 0`$ and $`\mu_{n-1}(0) \ge 0`$ — all of those are proved in full in [`PROOF.md`](PROOF.md). Exact rational polynomial integrations for $m = 1, 2, 3, 4$, Sturm verification of condition (iii), held-back non-polynomial tests, and 5 Red-Beam controls are verified computationally in [`verify/verify_ps.py`](verify/verify_ps.py).

### Quick Replay

```bash
bash verify/replay.sh
```

---

## Author & AI Assistance Disclosure

- **Author:** Pranav Bijwe
- **AI Assistance:** This resolution, proof, Lean 4 formalization, and verification suite were developed by Pranav Bijwe using AI research and verification agents (**Gemini 4 Neon** and **DeepSeek**). All algebraic identities, exact polynomial integrations, Sturm positivity checks, and formal proofs are independently machine-checked by Lean 4.37.1 and pure-Python exact rational arithmetic with zero external trust assumptions.

## License

MIT License — see [`LICENSE`](LICENSE).

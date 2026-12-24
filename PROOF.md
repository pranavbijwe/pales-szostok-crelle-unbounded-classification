# Complete Resolution of the Páles–Szostok Open Question (*Crelle's Journal*, 2025)

**Primary Source:** Zsolt Páles & Tomasz Szostok, *"Orderings on measures induced by higher-order monotone functions"*, *J. Reine Angew. Math. (Crelle's Journal)* (`doi:10.1515/crelle-2025-0089`, Dec 17, 2025; `arXiv:2503.21678v1`), Section 4, Theorem 14 and the immediately following Remark.

---

## 1. Setup and Main Classification Theorem

Let $I \subseteq \mathbb{R}$ be a nonempty open interval, and let $\mu$ be a bounded signed Borel measure on $[0, 1]$. For $k \in \mathbb{N} \cup \{0\}$, define the $k$-th moment and tail integrals (with $0^0 := 1$):

$$\mu_k(0) := \int_{[0,1]} t^k\,d\mu(t), \qquad \mu_k^+(\tau) := \int_{(\tau, 1]} (t - \tau)^k\,d\mu(t) \quad (\tau \in [0, 1]).$$

Let $M_{k^+}(I)$ be the cone of $k$-increasing functions on $I$ (all $k$-th divided differences $f[x_0, \dots, x_k] \ge 0$ for pairwise distinct $x_0, \dots, x_k \in I$: $0$-increasing means nonnegative, $1$-increasing means nondecreasing, $2$-increasing means convex, $3$-increasing means $3$-convex). Set $M_{m^+, \dots, n^+}(I) := \bigcap_{k=m}^n M_{k^+}(I)$. Consider the linear functional inequality

$$\int_{[0,1]} f\bigl((1-t)x + ty\bigr)\,d\mu(t) \ge 0 \qquad \forall\, x, y \in I \text{ with } x < y. \tag{1}$$

When $I$ is bounded from below, Páles–Szostok Theorem 14 characterizes (1) on $M_{m^+, \dots, n^+}(I)$ by:
- **(i)** $\mu_0(0) = \cdots = \mu_{m-1}(0) = 0$;
- **(ii)** $\mu_k(0) \ge 0$ for all $k \in \{m, \dots, n-1\}$;
- **(iii)** $\mu_{n-1}^+(\tau) \ge 0$ for all $\tau \in (0, 1]$.

The Remark after Theorem 14 observes that $\inf I > -\infty$ was used only to prove the necessity of (ii), and asks whether (ii) remains necessary when $I$ is **not** bounded from below.

**Main Theorem — Complete Classification for All Pairs $(m, n)$.**
Let $0 \le m < n$ be integers, and let $I \subseteq \mathbb{R}$ be any nonempty open interval that is not bounded from below (i.e., $I = (-\infty, b)$ with $b \in (-\infty, +\infty]$). Then condition (ii) of Theorem 14 is necessary for (1) to hold for all $f \in M_{m^+, \dots, n^+}(I)$ **if and only if $n - m \le 2$**.

Note: Theorem 14 in the source writes "Let 0 <= m < n be positive integers". Because Theorem A resolves $m = 0, n \ge 3$ and Theorem B resolves all strictly positive $1 \le m < n$ with $n - m \ge 3$, while Theorem C covers all $0 \le m < n$ with $n - m \le 2$, the classification is complete under either reading.

---

## 2. Theorem A — Explicit Atomic Counterexample for $m = 0$ and All $n \ge 3$

Define the 3-point atomic signed Borel measure on $[0, 1]$:

$$\mu_0 := 3\delta_0 - 3\delta_{1/2} + \delta_1.$$

Its total variation is $\|\mu_0\|_{\mathrm{TV}} = 7 < \infty$.

1. **Moments (Condition (ii) fails at $k = 1$):**
   $$\mu_0(0) = 3 - 3 + 1 = 1, \qquad \mu_1(0) = -\frac{3}{2} + 1 = -\frac{1}{2} < 0, \qquad \mu_k(0) = 1 - \frac{3}{2^k} > 0 \quad (k \ge 2).$$
2. **Tail integrals (Condition (iii) holds for all $n \ge 3$):** For any $k \ge 2$:
   - If $\tau \in [\frac{1}{2}, 1]$, then $\mu_k^+(\tau) = (1 - \tau)^k \ge 0$.
   - If $\tau \in (0, \frac{1}{2})$, setting $u = \frac{1}{2} - \tau \in (0, \frac{1}{2})$ gives $1 - \tau = \frac{1}{2} + u > 2u$, so
     $$\mu_k^+(\tau) = (1 - \tau)^k - 3\left(\frac{1}{2} - \tau\right)^k > (2^k - 3) u^k \ge u^k > 0.$$
   (In particular, for $k = 2$ on $[0, \frac{1}{2}]$, $\mu_2^+(\tau) = \frac{3}{8} - 2(\tau - \frac{1}{4})^2 \ge \frac{1}{4} > 0$.)
3. **Inequality (1) holds for all $f \in M_{0^+, \dots, n^+}(I)$ and all $n \ge 3$:**
   Let $I = (-\infty, b)$ and take any $x < y$ in $I$. Set $h := (y - x)/2 > 0$, $x_0 := x - h = (3x - y)/2$, $x_1 := x$, $x_2 := x + h = (x + y)/2$, and $x_3 := x + 2h = y$. Since $x_0 < x < y$ and $I$ is unbounded from below, $x_0 \in I$. For any function $f : I \to \mathbb{R}$, the uniform-grid third divided difference satisfies $6h^3 f[x_0, x_1, x_2, x_3] = f(x_3) - 3f(x_2) + 3f(x_1) - f(x_0)$, yielding the exact algebraic identity

   $$\int_{[0,1]} f\bigl((1-t)x + ty\bigr)\,d\mu_0(t) = 3f(x) - 3f\!\left(\frac{x+y}{2}\right) + f(y) = f(x_0) + 6h^3 f[x_0, x_1, x_2, x_3].$$

   Because $f \in M_{0^+, \dots, n^+}(I) \subseteq M_{0^+}(I) \cap M_{3^+}(I)$, both $f(x_0) \ge 0$ and $f[x_0, x_1, x_2, x_3] \ge 0$, so (1) holds identically. No smoothness or mollification is required.

**Remark (necessity of $\inf I = -\infty$):** On the bounded-below interval $I = (0, \infty)$, the linear function $f(u) = u$ lies in $M_{0^+, \dots, n^+}(I)$ for every $n \ge 1$, yet at $(x, y) = (1, 4)$ we have $3f(1) - 3f(\frac{5}{2}) + f(4) = 3 - \frac{15}{2} + 4 = -\frac{1}{2} < 0$.

---

## 3. Theorem B — Explicit Density Counterexample for All $m \ge 1$ and All $n \ge m + 3$

Fix an integer $m \ge 1$. Define the compactly supported polynomial bump

$$\rho(a) := a^m\left(\frac{1}{4} - a\right)^m \mathbf{1}_{[0, 1/4]}(a),$$

and form the shifted combination

$$w(s) := 3\rho(s) - 3\rho\!\left(s - \frac{1}{4}\right) + \rho\!\left(s - \frac{1}{2}\right) \qquad (s \in \mathbb{R}).$$

### 3.1 Regularity and Bounded Signed Borel Measure

Because $\rho$ vanishes to order $m$ at both endpoints $a = 0$ and $a = \frac{1}{4}$, we have $\rho \in C^{m-1}(\mathbb{R})$ with $\rho^{(j)}(0) = \rho^{(j)}(\frac{1}{4}) = 0$ for all $0 \le j \le m - 1$, and $\rho^{(m-1)}$ is Lipschitz (piecewise polynomial) on $\mathbb{R}$. Hence $w \in C^{m-1}(\mathbb{R})$ vanishes identically outside $(0, \frac{3}{4})$, satisfies $w^{(j)}(0) = w^{(j)}(\frac{1}{4}) = w^{(j)}(\frac{1}{2}) = w^{(j)}(\frac{3}{4}) = w^{(j)}(1) = 0$ for $0 \le j \le m - 1$, and has a bounded piecewise-polynomial derivative $w^{(m)} \in L^\infty([0, 1])$ (with finite jump discontinuities at $\{0, \frac{1}{4}, \frac{1}{2}, \frac{3}{4}\}$ and $w^{(m)} \equiv 0$ on $(\frac{3}{4}, 1)$ ).

Define the bounded signed Borel measure $\mu$ on $[0, 1]$ supported in $[0, \frac{3}{4}]$ by

$$d\mu(t) := q(t)\,dt, \qquad q(t) := (-1)^m w^{(m)}(t) \quad \text{a.e. on } [0, 1].$$

For every $\phi \in C^m([0, 1])$, applying $m$-fold integration by parts (justified by absolute continuity of $w^{(0)}, \dots, w^{(m-1)}$ and vanishing boundary terms at $t = 0$ and $t = 1$) gives

$$\int_{[0,1]} \phi(t)\,d\mu(t) = (-1)^m \int_0^1 \phi(t) w^{(m)}(t)\,dt = \int_0^{3/4} \phi^{(m)}(t) w(t)\,dt. \tag{2}$$

By the change of variables $t = a, a + \frac{1}{4}, a + \frac{1}{2}$ on the three translates in $w$, identity (2) rewrites as

$$\int_{[0,1]} \phi(t)\,d\mu(t) = \int_0^{1/4} \rho(a)\left[3\phi^{(m)}(a) - 3\phi^{(m)}\!\left(a + \frac{1}{4}\right) + \phi^{(m)}\!\left(a + \frac{1}{2}\right)\right]\!da. \tag{3}$$

Equivalently, $\mu_{m-1}^+(s) = +(m-1)!\,w(s)$ for all $s \in [0, 1]$.

### 3.2 Exact Moments (Condition (i) Holds; Condition (ii) Fails at $k = m + 1$)

Applying (3) to $\phi(t) = t^j$:
- For $0 \le j \le m - 1$, $\phi^{(m)} \equiv 0$, so **$\mu_j(0) = 0$** (condition (i) holds).
- For $j = m + k$ ($k \ge 0$), $\phi^{(m)}(t) = \frac{(m+k)!}{k!} t^k$, so

  $$\mu_{m+k}(0) = \frac{(m+k)!}{k!} \int_0^{1/4} \rho(a)\, B_k(a)\,da, \qquad B_k(a) := 3a^k - 3\!\left(a + \frac{1}{4}\right)^k + \left(a + \frac{1}{2}\right)^k.$$

  Inspecting $B_k(a)$ on $a \in (0, \frac{1}{4})$:
  - $k = 0$: $B_0(a) = 3 - 3 + 1 = 1 > 0 \implies \mu_m(0) > 0$.
  - **$k = 1$:** $B_1(a) = 3a - 3(a + \frac{1}{4}) + (a + \frac{1}{2}) = a - \frac{1}{4} < 0$ everywhere on $(0, \frac{1}{4})$. Since $\rho(a) > 0$ on $(0, \frac{1}{4})$, we obtain **$\mu_{m+1}(0) < 0$**, violating condition (ii) at $k = m + 1 \in \{m, \dots, n - 1\}$ whenever $n \ge m + 3$.
  - $k \ge 2$: We verify inductively that $B_k(a) > 0$ for all $a \in [0, \frac{1}{4})$: at $k = 2$, $B_2(a) = 3a^2 - 3(a + \frac{1}{4})^2 + (a + \frac{1}{2})^2 = (a - \frac{1}{4})^2 > 0$ on $[0, \frac{1}{4})$. For $k \ge 3$, $B_k(0) = \frac{2^k - 3}{4^k} > 0$ and $B_k'(a) = k B_{k-1}(a) > 0$ on $(0, \frac{1}{4})$, so $B_k(a) > 0$ on $[0, \frac{1}{4})$ and hence $\mu_{m+k}(0) > 0$ for all $k \ge 2$.

### 3.3 Proof of Inequality (1) for All $f \in M_{m^+, \dots, n^+}(I)$ ($n \ge m + 3$)

Let $I = (-\infty, b)$ with $b \in (-\infty, +\infty]$, let $n \ge m + 3 \ge 4$, and take $f \in M_{m^+, \dots, n^+}(I)$. By Popoviciu's theorem (Theorem 1 of Páles–Szostok), since $n \ge 4$, $f \in C^{n-2}(I)$ is automatically continuous on $I$. Fix any $x < y$ in $I$ and set $h := y - x > 0$. Choose $\varepsilon_0 > 0$ such that $y < b - \varepsilon_0$ (arbitrary $\varepsilon_0 > 0$ if $b = +\infty$).

For every $\varepsilon \in (0, \varepsilon_0)$, the shrunken domain $I_\varepsilon := (I - \varepsilon) \cap (I + \varepsilon) = (-\infty, b - \varepsilon)$ contains $[x, y]$ **and remains unbounded from below**. By Páles–Szostok's smoothing lemma (Lemma `\ref{fepsilon}` in the source), the mollified functions $f_\varepsilon \in C^\infty(I_\varepsilon) \cap M_{m^+, \dots, n^+}(I_\varepsilon)$ converge uniformly to $f$ on $[x, y]$ as $\varepsilon \to 0^+$.

Applying (3) to $\phi(t) := f_\varepsilon(x + ht) \in C^\infty([0, 1])$, for which $\phi^{(m)}(t) = h^m g_\varepsilon(x + ht)$ with $g_\varepsilon := f_\varepsilon^{(m)}$, we obtain

$$\int_{[0,1]} f_\varepsilon(x + ht)\,d\mu(t) = h^m \int_0^{1/4} \rho(a)\left[3g_\varepsilon(x + ha) - 3g_\varepsilon\!\left(x + h\Bigl(a + \frac{1}{4}\Bigr)\right) + g_\varepsilon\!\left(x + h\Bigl(a + \frac{1}{2}\Bigr)\right)\right]\!da.$$

Because $f_\varepsilon \in M_{m^+, \dots, n^+}(I_\varepsilon)$ and $n \ge m + 3$, the function $g_\varepsilon = f_\varepsilon^{(m)}$ satisfies $g_\varepsilon \ge 0$ and $g_\varepsilon^{(3)} = f_\varepsilon^{(m+3)} \ge 0$ on $I_\varepsilon$, so $g_\varepsilon \in M_{0^+}(I_\varepsilon) \cap M_{3^+}(I_\varepsilon)$. For every $a \in [0, \frac{1}{4}]$, set $X := x + ha$ and $H := h/4 > 0$. Then $X - H < X < X + H < X + 2H \le x + \frac{3}{4}h < y < b - \varepsilon$, so all four points lie in $I_\varepsilon$ (using unboundedness below of $I_\varepsilon$ for $X - H \in I_\varepsilon$). By the Theorem A divided-difference identity applied to $g_\varepsilon$,

$$3g_\varepsilon(X) - 3g_\varepsilon(X + H) + g_\varepsilon(X + 2H) = g_\varepsilon(X - H) + 6H^3 g_\varepsilon[X - H, X, X + H, X + 2H] \ge 0.$$

Since $h > 0$ and $\rho(a) \ge 0$, we obtain $\int_{[0,1]} f_\varepsilon((1-t)x + ty)\,d\mu(t) \ge 0$ for all $\varepsilon \in (0, \varepsilon_0)$. Letting $\varepsilon \to 0^+$ and using uniform convergence $f_\varepsilon \to f$ on $[x, y]$ together with $\|\mu\|_{\mathrm{TV}} < \infty$ proves (1) for $f$.

*Remark on half-closed intervals:* Even if $I = (-\infty, b]$ is half-closed (outside the paper's open-interval convention), Theorem A holds directly with no modification, and Theorem B also holds because $\mathrm{supp}(\mu) \subseteq [0, \frac{3}{4}]$ keeps $(1-t)x + ty \le \frac{1}{4}x + \frac{3}{4}y < b$ strictly inside $(-\infty, b)$.

---

## 4. Theorem C — Necessity of Condition (ii) When $n - m \le 2$

Let $I \subseteq \mathbb{R}$ be any nonempty open interval (bounded below or not), and suppose $\mu$ is a bounded signed Borel measure on $[0, 1]$ satisfying (1) for all $f \in M_{m^+, \dots, n^+}(I)$.

1. **Necessity of $\mu_m(0) \ge 0$ for all $0 \le m < n$:**
   The monomial $f(u) = u^m$ belongs to $C^\infty(\mathbb{R})$ with $f^{(m)}(u) = m! > 0$ and $f^{(\ell)}(u) = 0$ for all $\ell > m$; hence $f \in M_{m^+, \dots, n^+}(I)$. By Páles–Szostok's remark, condition (i) ($\mu_0(0) = \cdots = \mu_{m-1}(0) = 0$) is already necessary without assuming $\inf I > -\infty$. Substituting $f(u) = u^m$ into (1) for any $x < y$ in $I$ and expanding $((1-t)x + ty)^m = (x + (y-x)t)^m = \sum_{j=0}^m \binom{m}{j} x^{m-j} (y-x)^j t^j$ yields
   $$0 \le \int_{[0,1]} \bigl(x + (y-x)t\bigr)^m\,d\mu(t) = (y - x)^m \mu_m(0) \implies \mu_m(0) \ge 0.$$
   Alternatively, testing $f(u) = (u - x)^m \in M_{m^+, \dots, n^+}(I)$ directly gives $(y - x)^m \mu_m(0) \ge 0$ without invoking condition (i).

2. **Necessity of $\mu_{n-1}(0) \ge 0$ for all $n \ge 2$:**
   Fix $x < y$ in $I$ and consider the truncated power function

   $$\varphi_{x, n-1}^+(u) := (u - x)_+^{n-1}.$$

   Since $n - 1 \ge 1$, this function is continuous on $\mathbb{R}$ and lies in $M_{0^+, \dots, n^+}(I) \subseteq M_{m^+, \dots, n^+}(I)$ (Lemma `\ref{lem:pn+}` of Páles–Szostok). Evaluating (1) at $(x, y)$ directly gives

   ```math
   0 \le \int_{[0,1]} \bigl((y - x)t\bigr)_+^{n-1}\,d\mu(t) = (y - x)^{n-1} \int_{[0,1]} t^{n-1}\,d\mu(t) = (y - x)^{n-1} \mu_{n-1}(0) \implies \mu_{n-1}(0) \ge 0.
   ```

   (Equivalently, condition (iii) gives $\mu_{n-1}^+(\tau) \ge 0$ for all $\tau \in (0, 1]$; since $n - 1 \ge 1$ ensures $0^{n-1} = 0$, the Dominated Convergence Theorem yields $\mu_{n-1}(0) = \int_{(0,1]} t^{n-1}\,d\mu(t) = \lim_{\tau \downarrow 0} \mu_{n-1}^+(\tau) \ge 0$, even if $\mu$ has an atom at $0$.)

3. **Conclusion:**
   - If $n - m = 1$, then $\{m, \dots, n-1\} = \{m\}$, so condition (ii) reduces to $\mu_m(0) \ge 0$, which is necessary.
   - If $n - m = 2$, then $n \ge 2$ and $\{m, \dots, n-1\} = \{m, n-1\}$, so both $\mu_m(0) \ge 0$ and $\mu_{n-1}(0) \ge 0$ are necessary.
   - If $n - m \ge 3$, then Theorem A ($m = 0$) and Theorem B ($m \ge 1$) exhibit bounded signed Borel measures satisfying (1) on $M_{m^+, \dots, n^+}(I)$ with $\mu_{m+1}(0) < 0$, refuting necessity of condition (ii). $\blacksquare$

# Disproof of the Dyn–Farkhi Conjecture — Pure-Mathlib Lean 4 Formalization

Self-contained, first-party, clean-room **Lean 4 (`v4.34.1`)** formalization of the disproof of the **Dyn–Farkhi conjecture on Hausdorff convexification under Minkowski addition** ([MathDB `n5d7440b2795` / `#375200`](https://mathdb.com/p/n5d7440b2795/dyn-farkhi-conjecture-on-hausdorff-convexification-under-min), `ADynFarkhiConvexification`), depending **solely on Mathlib** (`d13f23b723b8a846827a245b89c10fc7d3f11612`).

## Mathematical Statement

For a nonempty compact subset $A \subset \mathbb{R}^n$, define its Hausdorff convexity defect

$$d(A) = \operatorname{convexityDefect}(A) = d_H\bigl(A, \operatorname{conv}(A)\bigr).$$

Dyn and Farkhi (2005) conjectured that $d(A + B)^2 \le d(A)^2 + d(B)^2$ holds for all nonempty compact $A, B \subset \mathbb{R}^n$ in every positive dimension $n$. While true for $n = 1$ and $n = 2$ (Meyer, 2025), the conjecture was disproved for $n \ge 3$ with $A \neq B$ by Fradelizi, Madiman, Marsiglietti, and Zvavitch (2018), and even in the symmetric setting $A = B$ by Peter van Hintum (`arXiv:2606.10815v1`, June 2026).

We formalize van Hintum's symmetric $n = 3$ counterexample $A_0 = T \cup \{v_1 + \varepsilon e_3, v_2 + \varepsilon e_3, v_3 + \varepsilon e_3\} \subset \mathbb{R}^3$ ($\varepsilon = 1/10$), where $T = \operatorname{conv}\{v_1, v_2, v_3\} \subset \mathbb{R}^2 \times \{0\}$ is a centered equilateral triangle of circumradius $1$, proving $d(A_0) \le 1/10$ and $d(A_0 + A_0) \ge 1/5$, so that

$$d(A_0 + A_0)^2 \ge \frac{1}{25} > \frac{1}{50} \ge d(A_0)^2 + d(A_0)^2.$$

## Main Formalized Theorems

Verified in [`Proof.lean`](Proof.lean) with **0 `sorry`, 0 `admit`, 0 warnings (`lake build --wfail`), 0 custom axioms**, and strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

| Declaration | Statement |
| :--- | :--- |
| `Submission.solution` / `DynFarkhi.dyn_farkhi_disproved` | Exact match to `Problem.Target` (`ADynFarkhiConvexification`): disproves `Conjecture` |
| `DynFarkhi.symmetric_dyn_farkhi_counterexample_dim3` | Stronger symmetric $A = B$ disproof in $\mathbb{R}^3$: `convexityDefect A₀ ^ 2 + convexityDefect A₀ ^ 2 < convexityDefect (A₀ + A₀) ^ 2` |
| `DynFarkhi.convexityDefect_A₀_le` | `convexityDefect A₀ ≤ 1 / 10` |
| `DynFarkhi.one_fifth_le_convexityDefect_sum` | `1 / 5 ≤ convexityDefect (A₀ + A₀)` |

## Verification

```bash
lake exe cache get
lake build --wfail
lake env lean Proof.lean
```

## Attribution

- **Original conjecture**: N. Dyn and E. Farkhi, *Set-valued approximations with Minkowski averages*, *Numer. Funct. Anal. Optim.* **25** (2005), 363–377.
- **Disproofs ($n \ge 3$)**: M. Fradelizi, M. Madiman, A. Marsiglietti, and A. Zvavitch (*EMS Surv. Math. Sci.* **5**, 2018); symmetric $A = B$ construction due to Peter van Hintum, *The sharp threshold for Hausdorff convexification under Minkowski addition*, `arXiv:2606.10815v1` (June 2026), Theorem 1.3.
- **Lean 4 formalization**: Qin Zhao (`@Drag0ndddd1118`), 100% original pure-Mathlib formalization.

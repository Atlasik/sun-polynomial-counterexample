# A Lean counterexample to Sun’s polynomial conjecture

[![DOI](https://zenodo.org/badge/github/1483910279.svg)](https://doi.org/10.5281/zenodo.24842982)

For the quartic $f(x)=-(4x^2+x-1)^2$, **every** polynomial $g$ in $\mathbb Z[x]$ makes $f+g^2$ reducible or zero.

This disproves polynomial conjecture (i) in the comments of [OEIS A185636](https://oeis.org/A185636). Zhi-Wei Sun asked whether every nonconstant integer polynomial $f$ admits an integer polynomial $g$ of degree at most $\deg f$ such that both $f+g$ and $f+g^2$ are irreducible in $\mathbb Z[x]$. The prime-number conjecture in the same entry is a separate question.

## Proof

Put $h=4x^2+x-1$. Since $f=-h^2$, we have

$$
f+g^2=(g-h)(g+h).
$$

If this product were irreducible, one factor would have to be a unit in $\mathbb Z[x]$, hence $1$ or $-1$. The two factors differ by $2h$, so the other factor would equal, up to sign, one of

$$
\begin{aligned}
2h-1 &= (2x-1)(4x+3),\\
2h+1 &= (2x+1)(4x-1).
\end{aligned}
$$

Both split into nonconstant factors. This contradicts irreducibility and rules out every $g$, regardless of degree.

## Check the proof in Lean

[SunPolynomial.lean](SunPolynomial.lean) contains two main theorems.

- `SunPolynomial.obstruction` proves that $f+g^2$ fails to be irreducible for every $g$.
- `SunPolynomial.counterexample` proves the negation of the full conjecture, including its degree condition.

The proof was checked with Lean 4.33.1 and [this Mathlib revision](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). With Git and [elan](https://github.com/leanprover/elan) installed, run these commands from the directory containing the proof.

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib-check
cd mathlib-check
git checkout 0df444a360eaa60ab8c11dca51a86af692955474
lake exe cache get
lake env lean ../SunPolynomial.lean
```

The final axiom check should report

```text
'SunPolynomial.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Attribution and review

OpenAI Codex generated the counterexample and the Lean formalization during an AI-assisted research session. Lean checked the formal proof. Priority remains open. If you know of an earlier solution or see a discrepancy between the OEIS statement and the formalization, please open an issue with the details.

## Citation

This formalization is archived on Zenodo.

- [Published release](https://doi.org/10.5281/zenodo.24842983)
- [Latest version](https://doi.org/10.5281/zenodo.24842982)

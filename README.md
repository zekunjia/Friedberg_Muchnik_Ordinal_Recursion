# Strong and weak reducibility in ordinal recursion theory

For every nonzero limit ordinal $\beta$, there are two $\beta$-recursively enumerable sets such that neither is strongly $\beta$-reducible to the other. These Lean 4 proofs also give a level $S_\beta$ at which, assuming $V=L$, any two subsets of $S_\beta$ are comparable under weak $\beta$-reducibility.

## Main results

Fix a nonzero limit ordinal $\beta$. Write $\beta=\omega\cdot\xi$ and $M=S_\beta=J_\xi$, where $J$ is the Jensen hierarchy. A $\beta$-recursively enumerable ($\beta$-r.e.) set is a subset of $M$ defined over $(M,\in)$ by a $\Sigma_1$ formula with finitely many parameters from $M$. All definability conditions below use this convention.

The **projectum** $p$ is the least ordinal for which there is a $\Sigma_1$ injection $\beta\to p$. Write $c$ for the least ordinal admitting a $\Sigma_1$ cofinal map into $\beta$, and $d$ for the least ordinal admitting one into $p$. In each case the map is total on its stated domain, and definability refers to its graph.

The Lean declarations below are in the namespace `OrdinalRecursion`.

| Statement | Lean declaration |
|---|---|
| There exist two strongly incomparable $\beta$-r.e. subsets of $M$. | `exists_strongly_incomparable` |
| If $c\lt p$ and $d\lt p$, there are two $\beta$-r.e. subsets of $p$ for which every proposed strong reduction in either direction fails on a [positive input](#positive-inputs) of order type $p$. | `exists_full_support_disagreement` |
| If $p\le c$, there are weakly incomparable $\beta$-r.e. subsets of $M$. | `weak_incomparable_high` |
| The projectum $p$ is recursively regular exactly when $d=p$. In this case there are weakly incomparable $\beta$-r.e. subsets of $p$. | `regularity_and_weak_incomparability` |

### Positive inputs

A positive input is a pair $(P,\varnothing)$ with $P\in M$. Suppose $c\lt p$ and $d\lt p$. There exist $\beta$-r.e. sets $A_0,A_1\subseteq p$, both containing $0$ and omitting $1$, with the following property. For each $i\in\{0,1\}$ and each $\Sigma_1$ relation $T\subseteq M^4$, there is a $P\in M$ with $P\subseteq p$ and $\operatorname{otp}(P)=p$ such that

$$
\neg\left(P\subseteq A_i\ \longleftrightarrow\quad
\exists U,V\in M\ \bigl(T(P,\varnothing,U,V)\land U\subseteq A_{1-i}\land V\cap A_{1-i}=\varnothing\bigr)\right).
$$

The pair is fixed before choosing $i$ or $T$. The witness $P$ may depend on both. The sets $U$ and $V$ range over the whole level. The declaration `exists_pair_for_all_evaluators` gives the same conclusion simultaneously for all binary $\Sigma_1$ relations $W\subseteq M^2$ and all indices $e\in M$, with $T(P,N,U,V)$ given by $W(e,\langle P,N,U,V\rangle)$. Tuples are right-associated Kuratowski pairs.

## Examples

The heights use ordinal multiplication. The notation $\aleph^L_\eta$ denotes the infinite cardinal of index $\eta$ in the constructible universe, starting at $\omega$. The hypothesis $V=L$ means that every set belongs to some Jensen level.

| Level $\beta$ | Hypothesis | $p$ | $c$ | $d$ | Lean declaration |
|---|---|---|---|---|---|
| $\aleph^L_\omega\cdot\omega$ | None | $\aleph^L_\omega$ | $\omega$ | $\omega$ | `AlephOmega.minima` |
| $\aleph^L_{\omega_1}\cdot\omega$ | $V=L$ | $\aleph^L_{\omega_1}$ | $\omega$ | $\omega_1$ | `AlephOmegaOne.minima` |

The first row gives an unconditional example with $c\lt p$ and $d\lt p$. The declaration `exists_level_with_full_support_disagreement` gives the level and the witnesses together. Under $V=L$ at the second level, `AlephOmegaOne.compare` proves weak comparability of arbitrary subsets of $M$. In particular, `AlephOmegaOne.separation` gives two weakly comparable $\beta$-r.e. sets that are strongly incomparable.

## Notation and definitions

Let $X,Y\subseteq M$. For $P,N\in M$, write

$$
H_X(P,N)\quad\Longleftrightarrow\quad P\subseteq X\ \land\ N\cap X=\varnothing.
$$

**Strong reducibility.** A strong $\beta$-reduction of $X$ to $Y$ is one $\Sigma_1$ relation $T$ such that for every $P,N\in M$,

$$
H_X(P,N)\quad\Longleftrightarrow\quad
\exists U,V\in M\ \bigl(T(P,N,U,V)\land H_Y(U,V)\bigr).
$$

**Weak reducibility.** A weak $\beta$-reduction of $X$ to $Y$ consists of two $\Sigma_1$ relations $E_+$ and $E_-$ such that for every $x\in M$,

$$
\begin{aligned}
x\in X &\quad\Longleftrightarrow\quad \exists U,V\in M\ \bigl(E_+(x,U,V)\land H_Y(U,V)\bigr),\\
x\notin X &\quad\Longleftrightarrow\quad \exists U,V\in M\ \bigl(E_-(x,U,V)\land H_Y(U,V)\bigr).
\end{aligned}
$$

**Recursive regularity.** The projectum $p$ is recursively regular if every total $f\colon\gamma\to p$ with $\gamma\lt p$ whose graph and its complement are $\Sigma_1$ has bounded range in $p$. Explicitly, some $\delta\lt p$ satisfies $f(i)\lt \delta$ for all $i\lt \gamma$.

| Notation | Lean expression |
|---|---|
| $M$ and its membership relation | `Obj β`, `Mem` |
| $X$ is $\beta$-r.e. | `Native1 Mem X` |
| $p$, $c$, $d$ | `projectum β`, `c β`, `d β` |
| $H_X(P,N)$ | `H Mem X P N` |
| Strong and weak reducibility | `Strong Mem X Y`, `Weak Mem X Y` |
| Recursive regularity of $p$ | `RecRegular β` |

## Build and verify

With Git and elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The [verification file](Verify.lean) checks the statements and audits the axiom dependencies of every local declaration. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [Using the library](BUILD.md) for imports, the source index and kernel replay.

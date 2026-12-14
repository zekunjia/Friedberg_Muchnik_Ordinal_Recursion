# Strong and weak reducibility in ordinal recursion theory

For every nonzero limit ordinal $`\beta`$, there are two $`\beta`$-recursively enumerable sets such that neither is strongly $`\beta`$-reducible to the other. This Lean 4 formalization gives a positive answer to [Friedman’s Problem 2][problem].

The classical [Friedberg–Muchnik theorem](#references) gives two recursively enumerable sets of natural numbers of incomparable Turing degrees. The ordinal analogue depends on which reducibility one uses.

## Friedman’s question

Fix a nonzero limit ordinal $`\beta=\omega\cdot\xi`$ and let $`S_\beta=J_\xi`$ in Jensen’s hierarchy [J72, §2][jensen]. A set $`A\subseteq S_\beta`$ is **$`\beta`$-recursively enumerable** ($`\beta`$-r.e.) if it is $`\Sigma_1`$-definable over $`(S_\beta,\in)`$ with finitely many parameters from $`S_\beta`$. We use this convention for all relations and for the graphs of functions, following [Fri79][beta] and [CF99, §II][survey].

- The **$`\Sigma_1`$-projectum** $`\beta^\ast`$ is the least $`\delta\le\beta`$ admitting a total injective $`\Sigma_1(S_\beta)`$ map $`\beta\to\delta`$.
- The **$`\Sigma_1`$ cofinality of $`\beta`$**, denoted by $`\mathrm{cf}_{\Sigma_1}(\beta)`$, is the least $`\delta\le\beta`$ admitting a total cofinal $`\Sigma_1(S_\beta)`$ map $`\delta\to\beta`$.
- The **$`\Sigma_1^\beta`$ cofinality of $`\beta^\ast`$**, denoted by $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)`$, is the least $`\delta\le\beta`$ admitting a total cofinal $`\Sigma_1(S_\beta)`$ map $`\delta\to\beta^\ast`$. The superscript $`\beta`$ indicates that definability is still over $`S_\beta`$.

In [Fri81, Problem 2, p. 43][problem], Friedman asks whether there are incomparable $`\beta`$-r.e. degrees under [strong $`\beta`$-reducibility](#notation-and-definitions) when

```math
\mathrm{cf}_{\Sigma_1}(\beta)<\beta^\ast,\qquad
\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)<\beta^\ast,\qquad
\mathrm{cf}_{\Sigma_1}(\beta)\ne\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast).
```

On the same page Friedman credits Harrington with the case $`\mathrm{cf}_{\Sigma_1}(\beta)=\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\lt\beta^\ast`$.

Post’s problem as stated in [Fri80, p. 30][post] and [CF99, §II][reductions] asks for **weakly** incomparable $`\beta`$-r.e. sets. Strong reducibility implies weak reducibility (`Strong.weak`), so weak incomparability implies strong incomparability. The [second example](#examples) shows that the converse fails under $`V=L`$.

## Main results

All Lean declarations below are in the namespace `OrdinalRecursion`.

### New results

| Statement | Lean declaration |
| --- | --- |
| For every nonzero limit ordinal $`\beta`$ there are strongly incomparable $`\beta`$-r.e. subsets of $`S_\beta`$. This answers [Fri81, Problem 2][problem] in the case of unequal cofinalities. | `exists_strongly_incomparable` |
| If $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta^\ast`$ and $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\lt\beta^\ast`$, there are two $`\beta`$-r.e. subsets of $`\beta^\ast`$ such that every proposed strong reduction in either direction fails on a [positive input](#positive-inputs) of order type $`\beta^\ast`$. This holds whether or not the cofinalities are equal. | `exists_full_support_disagreement` |

The identity map on $`\beta^\ast`$ witnesses $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\le\beta^\ast`$. Thus the result on positive inputs and the two weak incomparability results below cover every nonzero limit ordinal.

### Lean proofs of known results

Friedman and Sacks announced the two weak incomparability results in [FS77, Theorems 2 and 3][fs]. Friedman’s [Theorem 3.13][high] includes the case $`\beta^\ast=\mathrm{cf}_{\Sigma_1}(\beta)`$. For [Theorem 9][regular], `recRegular_iff` identifies [recursive regularity](#notation-and-definitions) of $`\beta^\ast`$ with $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)=\beta^\ast`$.

| Statement | Lean declaration |
| --- | --- |
| If $`\beta^\ast\le\mathrm{cf}_{\Sigma_1}(\beta)`$, there are weakly incomparable $`\beta`$-r.e. subsets of $`S_\beta`$ [Fri79, Theorem 3.13, p. 195][high]. | `weak_incomparable_high` |
| If $`\beta^\ast`$ is recursively regular, there are weakly incomparable $`\beta`$-r.e. subsets of $`\beta^\ast`$ [Fri80, Theorem 9, p. 43][regular]. | `regularity_and_weak_incomparability` |
| Assuming $`V=L`$, at $`\beta=\aleph^L_{\omega_1}\cdot\omega`$ any two subsets of $`S_\beta`$ are weakly comparable. See [Fri81, Theorem 10(ii), p. 35][comparison] and [CF99, §II, discussion of Theorem 3][negative]. | `AlephOmegaOne.compare` |

Immediately after Theorem 10, Friedman states the weak comparability conclusion for subsets of $`\beta`$, as do Chong and Friedman in their survey. The Lean proof treats arbitrary subsets of $`S_\beta`$. The earlier negative solution in [Fri78, §1, p. 128][first] concerns $`\beta`$-r.e. sets at the $`\omega`$-th primitive-recursively closed ordinal above $`\aleph^L_{\omega_1}`$.

### Positive inputs

A positive input has the form $`(P,\varnothing)`$ with $`P\in S_\beta`$. Suppose $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta^\ast`$ and $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\lt\beta^\ast`$. There are $`\beta`$-r.e. sets $`A_0,A_1\subseteq\beta^\ast`$, both containing $`0`$ and omitting $`1`$, with the following property.

For every $`i\in\lbrace 0,1\rbrace`$ and every $`\Sigma_1`$ relation $`T\subseteq S_\beta^4`$, there is a set $`P`$ with

$$
P\in S_\beta,\qquad P\subseteq\beta^\ast,\qquad \mathrm{otp}(P)=\beta^\ast
$$

such that

```math
\neg\Bigl(P\subseteq A_i\ \longleftrightarrow\quad
  \exists U,V\in S_\beta\,
  \bigl(T(P,\varnothing,U,V)\land U\subseteq A_{1-i}\land V\cap A_{1-i}=\varnothing\bigr)\Bigr).
```

The pair $`A_0,A_1`$ is fixed before $`i`$ and $`T`$ are chosen. The witness $`P`$ may depend on both. The order type of $`P`$ is taken in the ordinal ordering of $`\beta^\ast`$. The sets $`U,V`$ range over all of $`S_\beta`$.

The declaration `exists_pair_for_all_evaluators` gives the same conclusion simultaneously for all binary $`\Sigma_1`$ relations $`W\subseteq S_\beta^2`$ and all $`e\in S_\beta`$, with $`T(P,N,U,V)`$ given by $`W(e,\langle P,N,U,V\rangle)`$. Tuples are right-associated Kuratowski pairs.

**Significance.** Under the two strict inequalities $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta^\ast`$ and $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\lt\beta^\ast`$, we prove a stronger conclusion. For the pair constructed above, every proposed strong reduction in either direction fails on a containment question “Is $`P\subseteq A_i`$?” with $`P`$ of order type exactly $`\beta^\ast`$. The reduction may still use both membership and nonmembership information about the oracle $`A_{1-i}`$. The general strong incomparability theorem holds for every nonzero limit ordinal and leaves the form of the witnessing input unspecified.

## Examples

Here $`\aleph^L_\eta`$ is the infinite cardinal of index $`\eta`$ in the constructible universe, starting with $`\aleph^L_0=\omega`$. Multiplication is ordinal multiplication. The hypothesis $`V=L`$ says that every set belongs to some Jensen level.

| Level $`\beta`$ | $`\aleph^L_\omega\cdot\omega`$ | $`\aleph^L_{\omega_1}\cdot\omega`$ |
| --- | --- | --- |
| Additional hypothesis | None | $`V=L`$ |
| $`\beta^\ast`$ | $`\aleph^L_\omega`$ | $`\aleph^L_{\omega_1}`$ |
| $`\mathrm{cf}_{\Sigma_1}(\beta)`$ | $`\omega`$ | $`\omega`$ |
| $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)`$ | $`\omega`$ | $`\omega_1`$ |
| Identification of the cardinal | `AlephOmega.isAlephL` | `AlephOmegaOne.isAlephL` |
| Projectum and cofinalities | `AlephOmega.minima` | `AlephOmegaOne.minima` |

- **Equal cofinalities.** At the first level $`\mathrm{cf}_{\Sigma_1}(\beta)=\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)=\omega\lt\beta^\ast`$ without assuming $`V=L`$. The declaration `AlephOmega.disagreement_at_height` proves the positive-input conclusion for the universal table `codedTable`. By `codedTable_spec`, every proposed strong reduction occurs in this table. The existential statement is `exists_level_with_full_support_disagreement`.
- **Unequal cofinalities.** Under $`V=L`$, the second level satisfies $`\mathrm{cf}_{\Sigma_1}(\beta)=\omega\lt\omega_1=\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\lt\beta^\ast`$. The proof of `AlephOmegaOne.separation` uses `AlephOmegaOne.compare` to obtain two $`\beta`$-r.e. subsets of $`\beta^\ast`$ that are strongly incomparable and weakly comparable.

## Notation and definitions

Let $`X,Y\subseteq S_\beta`$. For $`P,N\in S_\beta`$, write

```math
H_X(P,N)\quad\Longleftrightarrow\quad P\subseteq X\ \land\ N\cap X=\varnothing.
```

**Strong reducibility.** We write $`X\le_\beta Y`$ if there is a single $`\Sigma_1`$ relation $`T\subseteq S_\beta^4`$ such that for all $`P,N\in S_\beta`$,

```math
H_X(P,N)\quad\Longleftrightarrow\quad
\exists U,V\in S_\beta\ \bigl(T(P,N,U,V)\land H_Y(U,V)\bigr).
```

The declaration `strong_iff_separate` proves equivalence with the two tests in [CF99, §II][reductions]. One tests $`P\subseteq X`$ and the other tests $`N\cap X=\varnothing`$, each using its own $`\Sigma_1`$ relation and the same oracle $`Y`$.

**Weak reducibility.** We write $`X\le_{w\beta}Y`$ if there are $`\Sigma_1`$ relations $`E_+,E_-\subseteq S_\beta^3`$ such that for all $`x\in S_\beta`$,

```math
\begin{aligned}
x\in X &\quad\Longleftrightarrow\quad \exists U,V\in S_\beta\ \bigl(E_+(x,U,V)\land H_Y(U,V)\bigr),\\
x\notin X &\quad\Longleftrightarrow\quad \exists U,V\in S_\beta\ \bigl(E_-(x,U,V)\land H_Y(U,V)\bigr).
\end{aligned}
```

The declaration `signed_iff_weak` proves equivalence with the formulation in [Fri80, p. 30][post] using one relation with an extra argument to distinguish the two tests.

**Recursive regularity.** Let $`\gamma\lt\beta^\ast`$ and let $`f\colon\gamma\to\beta^\ast`$ be a total function whose graph and its complement in $`S_\beta^2`$ are both $`\Sigma_1`$. The projectum $`\beta^\ast`$ is recursively regular if every such function has bounded range [Fri80, p. 40][regularity]. That is, for each such $`f`$ there is a $`\delta\lt\beta^\ast`$ with $`f(i)\lt\delta`$ for all $`i\lt\gamma`$.

| Notation | Lean expression |
| --- | --- |
| $`S_\beta`$ and its membership relation | `Obj β`, `Mem` |
| $`X`$ is $`\beta`$-r.e. | `Native1 Mem X` |
| $`\beta^\ast`$ | `projectum β` |
| $`\mathrm{cf}_{\Sigma_1}(\beta)`$ | `sigmaOneCof β` (`recCof β β`) |
| $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)`$ | `projectumCof β` (`recCof β (projectum β)`) |
| $`H_X(P,N)`$ | `H Mem X P N` |
| $`X\le_\beta Y`$, $`X\le_{w\beta}Y`$ | `Strong Mem X Y`, `Weak Mem X Y` |
| Recursive regularity of $`\beta^\ast`$ | `RecRegular β` |
| $`\rho=\aleph^L_\eta`$ | `IsAlephL η ρ` |
| $`V=L`$ | `AlephOmegaOne.Constructible` |

## Build and verify

With Git and elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The [verification file](Verify.lean) checks the statements and audits the axiom dependencies of every local declaration. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [Using the library](BUILD.md) for imports, the source index and kernel replay.

## References

- **CF99.** C. T. Chong and Sy D. Friedman. *Ordinal recursion theory*. In *Handbook of Computability Theory*, Studies in Logic and the Foundations of Mathematics **140**, 277–299, Elsevier, 1999. [DOI](https://doi.org/10.1016/S0049-237X(99)80025-1) · [Author version](https://arxiv.org/abs/math/9609203).
- **Friedberg57.** Richard M. Friedberg. *Two recursively enumerable sets of incomparable degrees of unsolvability (solution of Post’s problem, 1944)*. Proceedings of the National Academy of Sciences **43**(2), 236–238, 1957. [DOI](https://doi.org/10.1073/pnas.43.2.236) · [Full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC528418/).
- **Fri78.** Sy D. Friedman. *Negative solutions to Post’s problem, I*. In *Generalized Recursion Theory II*, Studies in Logic and the Foundations of Mathematics **94**, 127–133, North-Holland, 1978. [DOI](https://doi.org/10.1016/S0049-237X(08)70930-3) · [Author copy](https://www.logic.univie.ac.at/~dsyfriedman/papers/neg.solns.1.pdf).
- **Fri79.** Sy D. Friedman. *$`\beta`$-recursion theory*. Transactions of the American Mathematical Society **255**, 173–200, 1979. [DOI](https://doi.org/10.1090/S0002-9947-1979-0542876-7) · [Author copy][beta].
- **Fri80.** Sy D. Friedman. *Post’s problem without admissibility*. Advances in Mathematics **35**(1), 30–49, 1980. [DOI](https://doi.org/10.1016/0001-8708(80)90042-0) · [Author copy][post].
- **Fri81.** Sy D. Friedman. *Negative solutions to Post’s problem, II*. Annals of Mathematics **113**(1), 25–43, 1981. [DOI](https://doi.org/10.2307/1971132) · [Author copy](https://www.logic.univie.ac.at/~dsyfriedman/papers/neg.solns.2.pdf).
- **FS77.** Sy D. Friedman and Gerald E. Sacks. *Inadmissible recursion theory*. Bulletin of the American Mathematical Society **83**(2), 255–256, 1977. [DOI](https://doi.org/10.1090/S0002-9904-1977-14289-4) · [Author copy](https://www.logic.univie.ac.at/~dsyfriedman/papers/joint.gerald.pdf).
- **J72.** R. Björn Jensen. *The fine structure of the constructible hierarchy*. Annals of Mathematical Logic **4**(3), 229–308, 1972. [DOI](https://doi.org/10.1016/0003-4843(72)90001-0) · [PDF][jensen].
- **Muchnik56.** A. A. Muchnik. *On the unsolvability of the problem of reducibility in the theory of algorithms* (in Russian). Doklady Akademii Nauk SSSR **108**(2), 194–197, 1956.

[problem]: https://www.logic.univie.ac.at/~dsyfriedman/papers/neg.solns.2.pdf#page=20
[jensen]: https://www.math.cmu.edu/users/laiken/papers/FineStructure.pdf
[beta]: https://www.logic.univie.ac.at/~dsyfriedman/papers/beta.rec.pdf
[survey]: https://arxiv.org/pdf/math/9609203#page=13
[reductions]: https://arxiv.org/pdf/math/9609203#page=14
[post]: https://www.logic.univie.ac.at/~dsyfriedman/papers/posts.problem.without.admissibility.pdf
[fs]: https://www.logic.univie.ac.at/~dsyfriedman/papers/joint.gerald.pdf#page=2
[high]: https://www.logic.univie.ac.at/~dsyfriedman/papers/beta.rec.pdf#page=24
[regular]: https://www.logic.univie.ac.at/~dsyfriedman/papers/posts.problem.without.admissibility.pdf#page=14
[comparison]: https://www.logic.univie.ac.at/~dsyfriedman/papers/neg.solns.2.pdf#page=12
[negative]: https://arxiv.org/pdf/math/9609203#page=16
[first]: https://www.logic.univie.ac.at/~dsyfriedman/papers/neg.solns.1.pdf#page=2
[regularity]: https://www.logic.univie.ac.at/~dsyfriedman/papers/posts.problem.without.admissibility.pdf#page=11

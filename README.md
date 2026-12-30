# Strong and weak reducibility in ordinal recursion theory

For every nonzero limit ordinal $`\beta`$, there are two $`\beta`$-recursively enumerable subsets of $`S_\beta`$ such that neither is strongly $`\beta`$-reducible to the other. This Lean 4 formalization gives a positive answer to [Friedman’s Problem 2][problem]. At every such ordinal, the [complete strong degree](#main-results-on-splitting-strong-degrees) is also the join of two strictly smaller $`\beta`$-r.e. strong degrees.

A paper presenting these results and their proofs is in preparation.

To the best of our knowledge, the results labelled new below have not previously appeared in the stated generality.

The classical Friedberg–Muchnik theorem gives two recursively enumerable sets of natural numbers of incomparable Turing degrees ([Friedberg57][friedberg], [Muchnik56][muchnik]). The ordinal analogue depends on which reducibility one uses.

## Friedman’s question

Fix a nonzero limit ordinal $`\beta=\omega\cdot\xi`$ and let $`S_\beta=J_\xi`$ in Jensen’s hierarchy [J72, §2][levels]. We allow finitely many parameters from $`S_\beta`$ in definitions over $`(S_\beta,\in)`$. A $`\Sigma_1(S_\beta)`$ relation is defined by a finite, possibly empty, block of unbounded existential quantifiers followed by a bounded formula. Since $`S_\beta`$ is closed under pairing, [`SigmaOne.packed`](Friedberg_Muchnik_Ordinal_Recursion/Definability/Witness.lean#L16-L37) reduces this block to a single existential quantifier as in [J72, §0][syntax]. A map is $`\Sigma_1(S_\beta)`$ if its graph is.

A set $`A\subseteq S_\beta`$ is **$`\beta`$-recursively enumerable** ($`\beta`$-r.e.) if it is $`\Sigma_1(S_\beta)`$. A set $`P`$ is **$`\beta`$-finite** if $`P\in S_\beta`$ [Fri80, p. 30][post]. For background on projecta and cofinalities, see [CF99, §II][survey].

- The **$`\Sigma_1`$-projectum** $`\beta^\ast`$ is the least $`\delta\le\beta`$ admitting a total injective $`\Sigma_1(S_\beta)`$ map $`\beta\to\delta`$.
- The **$`\Sigma_1`$ cofinality of $`\beta`$**, denoted by $`\mathrm{cf}_{\Sigma_1}(\beta)`$, is the least $`\delta\le\beta`$ admitting a total cofinal $`\Sigma_1(S_\beta)`$ map $`\delta\to\beta`$.
- The **$`\Sigma_1^\beta`$ cofinality of $`\beta^\ast`$**, denoted by $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)`$, is the least $`\delta\le\beta^\ast`$ admitting a total cofinal $`\Sigma_1(S_\beta)`$ map $`\delta\to\beta^\ast`$. The superscript $`\beta`$ indicates that definability is still over $`S_\beta`$.

**The domain bound.** [Fri79, p. 178][minima] bounds the domain by the target limit ordinal, here $`\beta^\ast`$ (`projectum_limit`). Allowing $`\delta\le\beta`$ gives the same minimum. The identity on $`\beta^\ast`$ is a cofinal $`\Sigma_1(S_\beta)`$ map, so the least such $`\delta`$ already satisfies $`\delta\le\beta^\ast`$. [`recCof_isLeast`](Friedberg_Muchnik_Ordinal_Recursion/Recursion/Minima.lean#L84-L93) proves this for every target $`\gamma\le\beta`$.

A **$`\beta`$-r.e. degree** is the equivalence class of a $`\beta`$-r.e. set under mutual [strong $`\beta`$-reducibility](#notation-and-definitions). Strong reducibility is reflexive and transitive (`Strong.refl`, `Strong.trans`), so it orders these degrees [Fri80, p. 30][post]. Friedman asks which ordinals admit incomparable $`\beta`$-r.e. degrees [Fri80, §5, question (2), p. 48][questions]. In [Fri81, Problem 2, p. 43][problem], he asks for a proof that such degrees exist when

```math
\mathrm{cf}_{\Sigma_1}(\beta)<\beta^\ast,\qquad
\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)<\beta^\ast,\qquad
\mathrm{cf}_{\Sigma_1}(\beta)\ne\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast).
```

On the same page Friedman credits Harrington with the case $`\mathrm{cf}_{\Sigma_1}(\beta)=\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\lt\beta^\ast`$. The formalization includes a proof of this case.

Post’s problem as stated in [Fri80, p. 30][post] and [CF99, §II][reductions] asks for **weakly** incomparable $`\beta`$-r.e. sets. Strong reducibility implies weak reducibility (`Strong.weak`), so weak incomparability implies strong incomparability. The [second example](#examples) shows that the converse fails under $`V=L`$.

Sacks calls a pair of strongly incomparable $`\beta`$-r.e. sets a “weak solution” to Post’s problem and leaves open whether every limit ordinal admits one [Sac90, ch. IX, §6, pp. 227–228][sacks-ix]. His sketch uses $`L_\beta`$ in place of Jensen’s hierarchy. The results here are over $`S_\beta`$.

## Main results on incomparability

All Lean declarations in this section are in the namespace `OrdinalRecursion`.

### New results

| Statement | Lean declaration |
| --- | --- |
| For every nonzero limit ordinal $`\beta`$ there are strongly incomparable $`\beta`$-r.e. subsets of $`S_\beta`$. This answers [Fri80, §5, question (2)][questions] and [Fri81, Problem 2][problem]. | `exists_strongly_incomparable` |
| If $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta^\ast`$ and $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\lt\beta^\ast`$, there are two $`\beta`$-r.e. subsets of $`\beta^\ast`$, each containing $`0`$ and omitting $`1`$, such that every proposed strong reduction in either direction fails on a [positive input](#positive-inputs) $`(P,\varnothing)`$ with $`P\in S_\beta`$, $`P\subseteq\beta^\ast`$ and $`\mathrm{otp}(P)=\beta^\ast`$. This holds whether or not the cofinalities are equal. | `exists_full_support_disagreement` |

The second theorem covers the case where both cofinalities are strictly below $`\beta^\ast`$. Otherwise, either $`\beta^\ast\le\mathrm{cf}_{\Sigma_1}(\beta)`$ or $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)=\beta^\ast`$, since $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\le\beta^\ast`$ (`projectumCof_le`). In each of these cases the weak incomparability results below give strong incomparability.

### Lean proofs of known results

Friedman and Sacks announced both weak incomparability results in [FS77, Theorems 2 and 3, p. 256][fs], where they credit Theorem 3 to S. D. Friedman. The first row records the weak incomparability conclusion of [Fri79, Theorem 3.13][high], including equality. Sacks and Simpson proved weak incomparability for admissible $`\beta`$, that is, when $`\mathrm{cf}_{\Sigma_1}(\beta)=\beta`$ ([SS72, Theorem 4.1, p. 351 and §5][sacks-simpson], [Fri80, p. 30][post]). The second row uses the characterization of [recursive regularity](#notation-and-definitions) proved in `recRegular_iff`.

| Statement | Lean declaration |
| --- | --- |
| If $`\beta^\ast\le\mathrm{cf}_{\Sigma_1}(\beta)`$, there are weakly incomparable $`\beta`$-r.e. subsets of $`S_\beta`$ [Fri79, Theorem 3.13, p. 195][high]. | `weak_incomparable_high` |
| The projectum $`\beta^\ast`$ is recursively regular if and only if $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)=\beta^\ast`$. Under these equivalent conditions there are weakly incomparable $`\beta`$-r.e. subsets of $`\beta^\ast`$ [Fri80, Theorem 9, p. 43][regular]. | `regularity_and_weak_incomparability` |

**Weak comparability.** In [Fri78, §1, p. 128][first], Friedman proved weak comparability of $`\beta`$-r.e. sets at the $`\omega`$-th primitive-recursively closed ordinal above $`\aleph^L_{\omega_1^L}`$. Both cardinals are computed in the constructible universe $`L`$. An ordinal is primitive-recursively closed if every primitive recursive ordinal function takes arguments below it to a value below it. See the [examples](#examples) for the cardinal notation and the later comparison theorem.

### Positive inputs

For $`X,Y\subseteq S_\beta`$, a **proposed strong reduction** of $`X`$ to $`Y`$ is a $`\Sigma_1(S_\beta)`$ relation $`T\subseteq S_\beta^4`$. It **fails** at $`(P,N)`$ if the two sides of the [defining equivalence for strong reducibility](#notation-and-definitions) have different truth values at that input. A **positive input** is a pair $`(P,\varnothing)`$ with $`P\in S_\beta`$. It asks whether the $`\beta`$-finite set $`P`$ is contained in $`X`$. Either a false positive or a false negative counts as a failure.

Suppose $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta^\ast`$ and $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\lt\beta^\ast`$. There are $`\beta`$-r.e. sets $`A_0,A_1\subseteq\beta^\ast`$, both containing $`0`$ and omitting $`1`$, with the following property.

For every $`i\in\lbrace 0,1\rbrace`$ and every $`\Sigma_1`$ relation $`T\subseteq S_\beta^4`$, there is a set $`P`$ with

```math
P\in S_\beta,\qquad P\subseteq\beta^\ast,\qquad \mathrm{otp}(P)=\beta^\ast
```

such that

```math
\neg\Bigl(P\subseteq A_i\ \longleftrightarrow\quad
  \exists U,V\in S_\beta\,
  \bigl(T(P,\varnothing,U,V)\land U\subseteq A_{1-i}\land V\cap A_{1-i}=\varnothing\bigr)\Bigr).
```

The pair $`A_0,A_1`$ is fixed before $`i`$ and $`T`$ are chosen. The witness $`P`$ may depend on both. The sets $`U,V`$ range over all of $`S_\beta`$. Under the hypotheses above, [`OrderType.length_eq_orderType`](Friedberg_Muchnik_Ordinal_Recursion/OrderType/Cardinal.lean#L74-L110) identifies `OrderType.length P` with the order type of $`P`$ in the ordinal ordering of $`\beta^\ast`$.

The declaration `exists_pair_for_all_evaluators` gives the same conclusion simultaneously for all binary $`\Sigma_1`$ relations $`W\subseteq S_\beta^2`$ and all $`e\in S_\beta`$, with $`T(P,N,U,V)`$ given by $`W(e,\langle P,N,U,V\rangle)`$. Tuples are right-associated Kuratowski pairs.

**Significance.** Strong incomparability alone allows the witnessing question to involve both positive and negative information about $`A_i`$. Under the two strict inequalities $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta^\ast`$ and $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\lt\beta^\ast`$, it suffices to ask “Is $`P\subseteq A_i`$?” for sets $`P`$ of order type exactly $`\beta^\ast`$. Even on these questions, no proposed reduction is always correct, although it may use both membership and nonmembership information about the oracle $`A_{1-i}`$.

## Main results on splitting strong degrees

Fix a nonzero limit ordinal $`\beta`$. In this section, degrees are strong degrees of $`\beta`$-r.e. sets. The Lean declarations are in the namespace [`OrdinalRecursion.Splitting`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/).

Write $`A\equiv_\beta B`$ for mutual [strong reducibility](#notation-and-definitions) and $`A\lt_\beta B`$ for $`A\le_\beta B`$ and $`B\nleq_\beta A`$. Write $`\deg_\beta A`$ for the degree of $`A`$ and $`\mathbf{0}`$ for the degree of $`\varnothing`$. The join $`\deg_\beta A\vee\deg_\beta B`$ is the degree of $`A\oplus B=(\{0\}\times A)\cup(\{1\}\times B)`$ ([`join_le_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Join.lean#L99)).

A **nontrivial splitting** of a degree $`\mathbf{a}`$ is an equality $`\mathbf{a}=\mathbf{a}_0\vee\mathbf{a}_1`$ with $`\mathbf{a}_i\lt\mathbf{a}`$ for $`i=0,1`$. A degree admitting such a splitting is **join-reducible**. The two factors are incomparable, since otherwise their join would equal the larger one.

An **enumerable partition** of $`A`$ is a disjoint union $`A=X_0\sqcup X_1`$ into two $`\beta`$-r.e. sets. It **realizes a nontrivial splitting** of $`\deg_\beta A`$ if

```math
X_0<_\beta A,\qquad X_1<_\beta A,\qquad A\equiv_\beta X_0\oplus X_1.
```

[`NontrivialDegreeSplitting`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Criteria.lean#L17) requires these three conditions for $`\beta`$-r.e. sets $`X_0,X_1`$. [`RealizesNontrivialSplitting`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Criteria.lean#L22) also requires that they partition $`A`$. Every nontrivial splitting can be realized on **some** representative by partitioning $`X_0\oplus X_1`$ into its two tagged copies ([`NontrivialDegreeSplitting.tagged`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Degrees.lean#L85)). Whether it can be realized on a **given** representative is a separate question.

Let $`\mathcal{U}(e,y)`$ be the fixed $`\Sigma_1(S_\beta)`$ relation [`OrdinalRecursion.SectionOfCode`](Friedberg_Muchnik_Ordinal_Recursion/Eval/Diagonal.lean#L17). Its sections $`\{y\in S_\beta:\mathcal{U}(e,y)\}`$, for $`e\in S_\beta`$, are exactly the $`\beta`$-r.e. sets ([`OrdinalRecursion.FixedPoint.universal`](Friedberg_Muchnik_Ordinal_Recursion/Eval/FixedPoint.lean#L60)). Define

```math
W_{\langle e,t\rangle}=\{y\in S_\beta:\mathcal{U}(e,\langle t,y\rangle)\},\qquad
K=\{i\in S_\beta:i\in W_i\},
```

where $`W_i=\varnothing`$ if $`i`$ is not an ordered pair ([`sectionAt`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Diagonal.lean#L19), [`diagonal`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Diagonal.lean#L22)). The **universal diagonal** $`K`$ is $`\beta`$-r.e. and every $`\beta`$-r.e. set is strongly reducible to it ([`diagonal_native`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Diagonal.lean#L54), [`diagonal_complete`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Diagonal.lean#L69)). Write $`\mathbf{k}=\deg_\beta K`$ for the **complete degree**.

A set is **$`\beta`$-recursive** if it and its complement in $`S_\beta`$ are $`\beta`$-r.e. When $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$, the **half-jump** $`\mathbf{h}`$ is the greatest strong degree of a $`\beta`$-recursive set. Fix a $`\beta`$-recursive representative $`D`$ with $`K\le_{w\beta}D`$. Then $`\mathbf{0}\lt\mathbf{h}\lt\mathbf{k}`$ [Fri79, Theorem 3.4, p. 188][half-jump].

### New results

| Statement | Lean declaration |
| --- | --- |
| For every nonzero limit ordinal $`\beta`$, the complete degree $`\mathbf{k}`$ is the join of two strictly smaller degrees. If $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$, both factors can be chosen strictly above $`\mathbf{h}`$. | [`complete_degree_splits`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/SacksSplitting.lean#L55), [`split_above_half_jump`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/SacksSplitting.lean#L35) |
| The diagonal $`K`$ admits an enumerable partition realizing a nontrivial splitting of $`\mathbf{k}`$ **if and only if** $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$ or $`\beta^\ast=\beta`$. In the first case, both parts can have degree strictly above $`\mathbf{h}`$. | [`diagonal_realizes_splitting_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/SacksSplitting.lean#L65), [`diagonal_realizes_splitting_above_half_jump`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/SacksSplitting.lean#L45) |
| If $`\beta^\ast\lt\beta=\mathrm{cf}_{\Sigma_1}(\beta)`$ and $`K=\bigcup_{i\lt n}X_i`$ with $`n\lt\omega`$, then $`K\le_\beta X_i`$ for some $`i\lt n`$. The sets $`X_i`$ may overlap and need not be definable. The same conclusion holds for a finite cover $`A=\bigcup_{i\lt n}X_i`$ whenever $`K=f^{-1}(A)`$ for a total $`\Sigma_1(S_\beta)`$ map $`f:S_\beta\to S_\beta`$. | [`diagonal_finite_cover`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Cover.lean#L121), [`preimage_finite_cover`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Cover.lean#L149) |
| Suppose $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$. For any two degrees $`\mathbf{b}_0,\mathbf{b}_1\ge\mathbf{h}`$, there is an enumerable partition $`K=X_0\sqcup X_1`$ such that $`\deg_\beta X_i=\mathbf{b}_i`$ for $`i=0,1`$. Consequently, $`K\le_\beta X_0\oplus X_1`$ if and only if $`\mathbf{b}_0\vee\mathbf{b}_1=\mathbf{k}`$. | [`diagonal_partitions_above_half_jump`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Prescribed.lean#L121) |
| If $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$, every $`\beta`$-r.e. set $`A`$ admits an enumerable partition with both parts strongly reducible to $`D`$. | [`partition_below_weak_oracle`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/PartitionBound.lean#L81) |
| At $`\beta=\aleph^L_{\omega_1^L}\cdot\omega`$ there is a degree $`\mathbf{h}\lt\mathbf{x}\lt\mathbf{k}`$ that is **join-irreducible** among all $`\beta`$-r.e. strong degrees. Whenever $`\mathbf{x}=\mathbf{u}\vee\mathbf{v}`$, either $`\mathbf{x}=\mathbf{u}`$ or $`\mathbf{x}=\mathbf{v}`$. | [`Friedman.intermediate`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/FriedmanSplitting.lean#L28) |
| At the same ordinal, $`\mathbf{x}`$ can be chosen together with a degree $`\mathbf{h}\lt\mathbf{y}\lt\mathbf{x}`$ having [three representatives with different partition properties](#three-representatives-of-the-same-degree). | [`Friedman.three_partitions_with_dichotomy`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/LevelSplitting.lean#L107) |

**Scope of the results.** The ordinal $`\beta`$ is **admissible** if and only if $`\mathrm{cf}_{\Sigma_1}(\beta)=\beta`$ [Fri79, p. 178][minima]. Equivalently, $`S_\beta`$ satisfies $`\Sigma_1`$-Collection ([`collection_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Collection.lean#L186)). Shore proved splitting for all nonzero degrees at every admissible ordinal [Sho75b, Corollary 3.3, p. 73][shore]. In the range $`\beta^\ast\le\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$, Maass proved splitting above $`\mathbf{h}`$ when the $`\Sigma_2`$ cofinality of $`\beta`$ is at least its $`\Sigma_2`$ projectum [Maa79, pp. 214–215][maass-splitting]. Bailey reports that the general splitting problem remained open in this range when the $`\Sigma_2`$ projectum exceeds the $`\Sigma_2`$ cofinality, although degrees strictly between $`\mathbf{h}`$ and $`\mathbf{k}`$ were already known [Bai97, Theorem 1.2(b), p. 291][bailey]. For the complete degree, the first row removes Maass’s extra hypothesis and also covers $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta^\ast`$.

In [Maa79, p. 208][maass-definitions], the $`\Sigma_2`$ cofinality of $`\beta`$ is the least $`\delta`$ admitting a cofinal map $`\delta\to\beta`$, and the $`\Sigma_2`$ projectum is the least $`\delta`$ admitting an injection $`\beta\to\delta`$. In both definitions the graph must be $`\Sigma_2`$ over the level in question, here $`S_\beta`$.

A $`\beta`$-r.e. set $`X`$ is **tame** if $`\{P\in S_\beta:P\subseteq X\}`$ is $`\beta`$-r.e. [Maa78, p. 155][tame]. For $`\beta^\ast\le\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$, Maass proved that every $`\beta`$-r.e. subset of $`\beta`$ admits an enumerable partition into two tame sets [Maa78, Theorem 11, p. 161][maass-partition]. The Lean theorem [`exists_tame_partition`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/TamePartition.lean#L167) gives tame parts for every $`\beta`$-r.e. subset of $`S_\beta`$ whenever $`\beta^\ast\le\mathrm{cf}_{\Sigma_1}(\beta)`$. When $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$, every tame set has degree at most $`\mathbf{h}`$. The [partition bound](Friedberg_Muchnik_Ordinal_Recursion/Splitting/PartitionBound.lean#L79-L82) gives two parts of degree at most $`\mathbf{h}`$ even when $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta^\ast`$.

**Significance.** If $`\beta^\ast\lt\beta=\mathrm{cf}_{\Sigma_1}(\beta)`$, the complete degree splits, yet no enumerable partition of $`K`$ realizes such a splitting. If $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$, one can even partition $`K`$ into two sets of degree $`\mathbf{h}`$. Their union has degree $`\mathbf{k}`$, while their join has degree $`\mathbf{h}`$.

More generally, suppose $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$. Every $`\beta`$-r.e. set $`A`$ with $`A\nleq_\beta D`$ admits an enumerable partition into **two sets of degree exactly $`\mathbf{h}`$**. Indeed, take an enumerable partition $`A=Y_0\sqcup Y_1`$ with $`Y_i\le_\beta D`$. By [`modify_partition`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Modify.lean#L47) there is an enumerable partition $`A=X_0\sqcup X_1`$ with $`X_i\equiv_\beta D\oplus Y_i\equiv_\beta D`$ for both $`i`$.

**Shore’s question.** A set $`A\subseteq S_\beta`$ is **regular** if $`A\cap P\in S_\beta`$ for every $`P\in S_\beta`$. Suppose $`\beta=\omega\cdot\xi`$ is admissible and $`\beta^\ast\lt\beta`$. Then the $`\beta`$-th level $`L_\beta`$ of Gödel’s constructible hierarchy satisfies $`L_\beta=J_\xi=S_\beta`$ [J72, Lemma 2.15, p. 255][coincidence].

Shore observed that if the cofinality of $`\beta^\ast`$ computed in $`L_\beta`$ is less than the $`\Sigma_2`$ projectum of $`\beta`$, no nonregular $`\beta`$-r.e. set has an enumerable partition into two sets of strictly smaller degree [Sho75b, §5, p. 76][shore]. Since the diagonal $`K`$ is nonregular ([`diagonal_nonregular`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/RegularSplitting.lean#L89)), Shore’s observation already rules out an enumerable partition of $`K`$ realizing a nontrivial splitting of $`\mathbf{k}`$ in this case.

Shore asked whether every nonregular $`\beta`$-r.e. set admits an enumerable partition into two sets of strictly smaller degree when that cofinality is at least the $`\Sigma_2`$ projectum [Sho75b, §5, p. 76][shore].

The answer is **no**. For every admissible $`\beta`$ with $`\beta^\ast\lt\beta`$, there is a nonregular $`\beta`$-r.e. set $`A\subseteq\beta^\ast`$ of complete degree such that whenever $`A=\bigcup_{i\lt n}X_i`$ with $`n\lt\omega`$, we have $`A\le_\beta X_i`$ for some $`i\lt n`$ ([`exists_nonregular_complete_set`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/RegularSplitting.lean#L97)). In particular, every enumerable partition of this $`A`$ has a part of degree $`\mathbf{k}`$.

Shore formulates his question for subsets of $`\beta`$ [Sho75b, pp. 68, 76][shore]. To code the ordered pairs in $`K`$ by ordinals below $`\beta^\ast`$, take a total $`\Sigma_1(S_\beta)`$ injection $`j:S_\beta\to\beta^\ast`$ ([`projectum_embedding`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Cover.lean#L17)) and put $`A=j[K]`$. Then $`A`$ is $`\beta`$-r.e. and $`K=j^{-1}(A)`$. For any such cover of $`A`$, [`preimage_finite_cover`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Cover.lean#L149) gives $`K\le_\beta X_i`$ for some $`i`$. Since $`A\le_\beta K`$ by completeness, $`A\le_\beta X_i`$ as well. If $`A`$ were regular, taking $`P=\beta^\ast`$ would give $`A=A\cap\beta^\ast\in L_\beta=S_\beta`$. With $`A`$ as a parameter, $`\exists y\,(j(x)=y\land y\notin A)`$ would then be a $`\Sigma_1(S_\beta)`$ definition of the complement of $`K`$, contradicting [`diagonal_nonrecursive`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Diagonal.lean#L63).

Under the cofinality hypothesis in his question, Shore obtained a positive result for **simple** $`\beta`$-r.e. subsets of $`\beta^\ast`$ [Sho75a, Theorem 2.1, p. 32, and the remark on p. 39][shore-irregular]. In Shore’s terminology, a $`\beta`$-r.e. set $`C\subseteq\beta^\ast`$ is simple if $`\beta^\ast\setminus C`$ is unbounded in $`\beta^\ast`$ and $`C`$ meets every unbounded $`\beta`$-finite subset of $`\beta^\ast`$. Every such set is the disjoint union of two simple $`\beta`$-r.e. sets of strictly smaller degree.

**Owings’s conjecture.** Let $`\beta=\omega_1^{\mathrm{CK}}`$ be the first nonrecursive ordinal. The **metadegree** of a set of natural numbers is its strong $`\beta`$-degree [Sac66, pp. 1, 3][sacks-regular]. A lightface $`\Pi^1_1`$ set of natural numbers is **simple** in Owings’s sense if its complement is infinite and contains no infinite $`\Pi^1_1`$ subset. Owings proved that every such simple set is the disjoint union of two weakly incomparable $`\Pi^1_1`$ sets of strictly smaller metadegree. He conjectured that simplicity could not be dropped and suggested Kleene’s $`\mathcal O`$ as a possible counterexample [Owi71, pp. 434–435, 438][owings].

**Kleene’s $`\mathcal O`$ is a counterexample.** For every finite cover $`\mathcal O=\bigcup_{i\lt n}X_i`$, we have $`\mathcal O\le_\beta X_i`$ for some $`i\lt n`$. In particular, if the $`X_i`$ are $`\Pi^1_1`$, some $`X_i`$ has the same metadegree as $`\mathcal O`$.

For the general argument, let $`\beta`$ be admissible with $`\beta^\ast\lt\beta`$, and let $`A`$ be $`\beta`$-r.e. Suppose that for each $`\beta`$-r.e. set $`B\subseteq\beta^\ast`$ there is a total $`\Sigma_1(S_\beta)`$ map $`g:S_\beta\to S_\beta`$ such that $`x\in B\iff g(x)\in A`$ for every $`x\lt\beta^\ast`$. Then every finite cover $`A=\bigcup_{i\lt n}X_i`$ has a member $`X_i`$ with $`A\le_\beta X_i`$ ([`finite_cover_of_many_one_complete`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Cover.lean#L173)). Indeed, taking $`B=j[K]`$ gives $`K=(g\circ j)^{-1}(A)`$, so the cover theorem gives $`K\le_\beta X_i`$ and completeness gives $`A\le_\beta K`$.

The application to $`\mathcal O`$ uses classical facts outside the Lean formalization. The ordinal $`\beta=\omega_1^{\mathrm{CK}}`$ is admissible with $`\beta^\ast=\omega`$, and the $`\beta`$-r.e. subsets of $`\omega`$ are precisely the lightface $`\Pi^1_1`$ sets [Sac66, pp. 2–3, 6][sacks-regular]. Sacks tests inclusion in a set and in its complement on metafinite sets ($`\beta`$-finite sets of ordinals) [Sac66, p. 3][sacks-regular]. These are the [separate subset and disjointness tests](#notation-and-definitions). Failure of either test is witnessed by a single element. For sets of natural numbers we can restrict both inputs and oracle queries to subsets of $`\omega`$. Indeed, if $`Y\subseteq\omega`$, then $`P\subseteq Y`$ implies $`P\subseteq\omega`$ and $`N\cap Y=(N\cap\omega)\cap Y`$.

Kleene’s set $`\mathcal O`$ of ordinal notations is $`\Pi^1_1`$-complete under recursive many-one reductions [Sac90, ch. I, Theorem 2.2(i), p. 9, and Theorem 5.4, p. 19][sacks-i]. Thus for each $`\beta`$-r.e. set $`B\subseteq\omega`$ there is a recursive $`g:\omega\to\omega`$ with $`B=g^{-1}(\mathcal O)`$. Set $`g(x)=\omega`$ for $`x\in S_\beta\setminus\omega`$. This gives a total $`\Sigma_1(S_\beta)`$ map and preserves the preimage equality since $`\omega\notin\mathcal O`$. The general result now gives $`\mathcal O\le_\beta X_i`$ for some $`i`$. If the $`X_i`$ are $`\Pi^1_1`$, applying many-one completeness separately to each $`X_i`$ gives $`X_i\le_\beta\mathcal O`$ by [`strong_of_preimage`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Pullback.lean#L61).

Further new results give criteria for [partitioning a specified set](#partitions-of-a-specified-set), [prescribing the degrees of its parts](#prescribing-the-degrees-of-the-parts), and [splitting above the half-jump](#splitting-above-the-half-jump).

### Lean proofs of known results

Assume $`\beta`$ is admissible throughout the next table. By Sacks’s regular set theorem [Sac66, Theorem 1ᵅ, p. 6][sacks-regular], every $`\beta`$-r.e. degree has a regular $`\beta`$-r.e. representative ([`regular_representative`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Representative.lean#L309)). Shore’s splitting theorem applies to such representatives [Sho75b, Theorem, p. 66][shore].

| Statement | Lean declaration |
| --- | --- |
| A $`\beta`$-r.e. degree is join-reducible if and only if it is nonzero [Sho75b, Corollary 3.3, p. 73][shore]. | [`degree_splitting_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/RegularSplitting.lean#L59) |
| Given a regular $`\beta`$-r.e. set $`A`$ and a nonrecursive $`\beta`$-r.e. set $`B`$, there is an enumerable partition $`A=X_0\sqcup X_1`$ with $`B\nleq_\beta X_i`$ for both $`i`$. | [`regular_avoidance`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/RegularSplitting.lean#L23) |
| A regular $`\beta`$-r.e. set admits an enumerable partition realizing a nontrivial splitting of its degree if and only if it is nonrecursive. When $`\beta^\ast=\beta`$, this holds for every $`\beta`$-r.e. set. | [`regular_realizes_splitting_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/RegularSplitting.lean#L40), [`full_projectum_realizes_splitting_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/RegularSplitting.lean#L50) |
| Even if $`\beta^\ast\lt\beta`$, some $`\beta`$-r.e. representative of the complete degree admits an enumerable partition realizing a nontrivial splitting. | [`diagonal_splitting_of_collection`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/RegularSplitting.lean#L79) |

Friedman and Sacks announced the half-jump theorem in [FS77, Theorem 1][fs]. The description of the interval in the second row follows from [Maa79, pp. 214–215][maass-splitting] and [Fri82, Theorem 7 and Corollary 8][cones]. The last row follows by applying Sacks’s relativized splitting theorem [Sac63, Corollary 1, p. 217][sacks-splitting] with the Turing degree of $`R'`$ as the base degree.

| Statement | Lean declaration |
| --- | --- |
| If $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$, there is a $`\beta`$-recursive $`D`$ with $`K\le_{w\beta}D`$ and $`\varnothing\lt_\beta D\lt_\beta K`$. All $`\beta`$-recursive sets and all tame $`\beta`$-r.e. sets are strongly reducible to $`D`$ [Fri79, Theorem 3.4][half-jump]. | [`exists_half_jump`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/HalfJump.lean#L177) |
| If $`\beta^\ast=\mathrm{cf}_{\Sigma_1}(\beta)=\omega\lt\beta`$, the interval $`[\mathbf{h},\mathbf{k}]`$ is order-isomorphic to the Turing degrees of sets computably enumerable in $`R'`$ and computing $`R'`$, for some $`\beta`$-recursive $`R\subseteq\omega`$. The endpoints correspond to the Turing degrees of $`R'`$ and $`R''`$, respectively. | [`Numerical.degree_range`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/NumericalRange.lean#L102) |
| If $`\beta^\ast=\mathrm{cf}_{\Sigma_1}(\beta)=\omega\lt\beta`$, every degree strictly above $`\mathbf{h}`$ is the join of two strictly smaller degrees, both strictly above $`\mathbf{h}`$ [Fri82, Remark 1, p. 150][numerical-splitting]. | [`Numerical.above_half`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/NumericalSplitting.lean#L62) |

### Numerical representatives

The formalization also locates representatives of the degrees in this interval. If $`\beta^\ast=\mathrm{cf}_{\Sigma_1}(\beta)=\omega\lt\beta`$, **every** degree in $`[\mathbf{h},\mathbf{k}]`$, including both endpoints, has a representative contained in $`\omega`$ that is $`\beta`$-r.e. over $`(S_\beta,\in)`$ ([`numerical_representatives`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/NumericalRange.lean#L132)).

### Three representatives of the same degree

Let $`\beta=\aleph^L_{\omega_1^L}\cdot\omega`$. Both cardinals are computed in $`L`$. Friedman proved weak comparability at this ordinal under $`V=L`$ [Fri81, Theorem 10, p. 35][comparison]. The following conclusions concern strong degrees and hold without assuming $`V=L`$.

At this ordinal $`K`$ admits an enumerable partition realizing a nontrivial splitting with both parts strictly above $`\mathbf{h}`$ ([`Friedman.diagonal_realizes_splitting`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/FriedmanSplitting.lean#L16)).

The theorem [`Friedman.three_partitions_with_dichotomy`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/LevelSplitting.lean#L107) gives degrees satisfying

```math
\mathbf{h} < \mathbf{y} < \mathbf{x} < \mathbf{k}.
```

The degree $`\mathbf{x}`$ is join-irreducible. No lower bound on either proposed factor is assumed. The degree $`\mathbf{y}`$ has three $`\beta`$-r.e. representatives $`Z_0,Z_1,Z_2`$ with the following properties.

1. Every enumerable partition of $`Z_0`$ has comparable parts. Each part has degree at most $`\mathbf{h}`$ or degree exactly $`\mathbf{y}`$.
2. Some enumerable partition of $`Z_1`$ has incomparable parts of degrees strictly above $`\mathbf{h}`$ whose join is strictly below $`\mathbf{y}`$. No enumerable partition of $`Z_1`$ realizes a nontrivial splitting of $`\mathbf{y}`$.
3. Some enumerable partition of $`Z_2`$ realizes a nontrivial splitting of $`\mathbf{y}`$ with both parts strictly above $`\mathbf{h}`$.

In the construction, [`Friedman.Levels.level_split`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/LevelSplitting.lean#L37) splits $`\mathbf{y}`$ by partitioning a cofinal set of infinite cardinals of $`L`$ below $`\aleph^L_{\omega_1^L}`$ into two cofinal sets. The same argument applies again to either set of levels.

### Partitions of a specified set

Let $`A`$ be $`\beta`$-r.e. In a partition $`A=X_0\sqcup X_1`$, giving $`x\in A`$ color $`i`$ means putting $`x`$ in $`X_i`$. Two possibly overlapping $`\beta`$-r.e. sets $`O_0,O_1`$ covering $`A`$ specify which colors are permitted. A partition respects these permissions if $`X_i\subseteq O_i`$ for both $`i`$.

Fix $`W\subseteq A`$ with $`W\in S_\beta`$. Assume that some injection from $`W`$ into an ordinal below $`\beta^\ast`$ belongs to $`S_\beta`$. Consider either of the following requirements on an enumerable partition.

| Requirement | Lean criterion |
| --- | --- |
| The partition realizes a nontrivial splitting of $`\deg_\beta A`$. | [`exists_partition_realizing_splitting_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Criteria.lean#L89) |
| For prescribed sets $`Y_0,Y_1\subseteq S_\beta`$, the parts satisfy $`X_i\equiv_\beta Y_i`$ for both $`i`$. | [`realization_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Criteria.lean#L103) |

In each row, the required partition exists **if and only if** there are permissions $`O_0,O_1`$ satisfying the corresponding condition below. The same pair of permissions has both of the following properties.

- **Every** enumerable partition respecting the permissions meets the requirement.
- For **each** $`E\in S_\beta`$ with $`E\subseteq W`$ there is an enumerable partition respecting the permissions with $`X_1\cap W=E`$ ([`NontrivialSplittingCondition.prescribe`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Criteria.lean#L73), [`RealizationCondition.prescribe`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Criteria.lean#L79)).

#### Conditions on the permitted colors

For $`i=0,1`$ and $`P,N\in S_\beta`$, the [question](#notation-and-definitions) $`H_{X_i}(P,N)`$ asks whether $`P\subseteq X_i`$ and $`N\cap X_i=\varnothing`$. Call $`(P,N)`$ **possible** for $`i`$ if the answer is yes for some coloring of $`A`$ respecting the permissions, and **forced** for $`i`$ if it is yes for every such coloring. Here the coloring need not be definable. Equivalently,

```math
\begin{aligned}
(P,N)\text{ is possible for }i
&\iff P\cap N=\varnothing,\quad P\subseteq A\cap O_i,\quad N\cap A\subseteq O_{1-i},\\
(P,N)\text{ is forced for }i
&\iff P\subseteq A\setminus O_{1-i},\quad N\cap A\cap O_i=\varnothing.
\end{aligned}
```

For $`P,N,S,S'\in S_\beta`$, define $`Q_i(P,N,S,S')`$ to hold exactly when $`(P,N)`$ is possible for $`i`$,

```math
\begin{aligned}
A\cap O_0\cap O_1\cap P &\subseteq S  \subseteq A\cap P,\\
A\cap O_0\cap O_1\cap N &\subseteq S' \subseteq A\cap N,
\end{aligned}
```

and each of $`S\setminus W`$ and $`S'\setminus W`$ is the image of an ordinal below $`\mathrm{cf}_{\Sigma_1}(\beta)`$ under a map in $`S_\beta`$ ([`SideTest`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Permissions.lean#L31)).

Both criteria require $`W\subseteq O_0\cap O_1`$. They also require that for each color $`i`$ and each $`(P,N)`$ possible for $`i`$, there exist $`S,S'\in S_\beta`$ with $`Q_i(P,N,S,S')`$.

For relations $`F,G`$ on tuples from $`S_\beta`$, write $`F\preceq_1 G`$ if a single $`\Sigma_1(S_\beta)`$ relation $`T`$ satisfies $`F(x)\iff\exists y\,(T(x,y)\land G(y))`$ for every input tuple $`x`$, where $`y`$ has the arity of $`G`$.

- **Nontrivial splitting** ([`NontrivialSplittingCondition`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Criteria.lean#L25)). Require $`Q_i\preceq_1 H_A`$ and $`H_A\not\preceq_1 Q_i`$ for both colors. There must also be a single $`\Sigma_1(S_\beta)`$ relation $`R(P,N,U_0,V_0,U_1,V_1)`$ satisfying the following two implications for every $`P,N`$. If $`H_A(P,N)`$ holds, then $`R`$ holds for some output pairs $`(U_i,V_i)`$ forced for their respective colors. If $`R`$ holds for output pairs possible for their respective colors, then $`H_A(P,N)`$ holds. Possibility is tested separately for each color. The two pairs need not be possible in the same coloring.
- **Prescribed degrees** ([`RealizationCondition`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Criteria.lean#L30)). For each $`i`$, require $`Q_i\preceq_1 H_{Y_i}`$ and a $`\Sigma_1(S_\beta)`$ relation $`R_i(P,N,U,V)`$ satisfying the following two implications for every $`P,N`$. If $`H_{Y_i}(P,N)`$ holds, then $`R_i`$ holds for some $`(U,V)`$ forced for $`i`$. If $`R_i`$ holds for a pair possible for $`i`$, then $`H_{Y_i}(P,N)`$ holds.

#### Deleting a subset

Suppose $`R\subseteq A`$ and $`P\mapsto P\cap R`$ is a total $`\Sigma_1(S_\beta)`$ map from $`S_\beta`$ to itself. Then $`X_i\setminus R\equiv_\beta X_i`$ for both parts of every enumerable partition of $`A`$ if and only if both parts of every enumerable partition of $`R`$ have degree zero ([`deletion_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Deletion.lean#L122)).

### Prescribing the degrees of the parts

Suppose $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$ and $`A,Y_0,Y_1`$ are $`\beta`$-r.e. with $`D\lt_\beta A`$ and $`D\le_\beta Y_i`$ for $`i=0,1`$. When is there an enumerable partition $`A=X_0\sqcup X_1`$ with $`X_i\equiv_\beta Y_i`$ for both $`i`$?

A [prenex $`\Sigma_2(S_\beta)`$ definition](Friedberg_Muchnik_Ordinal_Recursion/Definability/Strict.lean#L44-L51) consists of a finite block of unbounded existential quantifiers followed by a finite block of unbounded universal quantifiers and a bounded formula. Either block may be empty, and parameters from $`S_\beta`$ are allowed.

For $`B\subseteq S_\beta`$ write $`F_B(P)`$ for $`P\subseteq B`$, where $`P\in S_\beta`$. For predicates on $`S_\beta`$, write $`F\preceq G`$ if there is a relation $`T`$ with a prenex $`\Sigma_2(S_\beta)`$ definition such that for every $`P\in S_\beta`$,

```math
F(P)\iff\exists U\in S_\beta\,(T(P,U)\land G(U)).
```

Write $`F\sim G`$ if both $`F\preceq G`$ and $`G\preceq F`$ hold ([`Offers`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/StrictOffers.lean#L16), [`Equivalent`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/StrictOffers.lean#L19)). For $`\beta`$-r.e. sets $`Z,Y`$ we have $`F_Z\sim F_Y`$ exactly when $`D\oplus Z\equiv_\beta D\oplus Y`$ ([`offers_equiv_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/FamilyDegrees.lean#L21)). The proof may therefore change the partition to obtain the prescribed degrees.

Each applicable row gives a necessary and sufficient condition for the requested partition to exist.

| Additional hypothesis | Equivalent condition | Lean declaration |
| --- | --- | --- |
| None | There is an enumerable partition $`A=Z_0\sqcup Z_1`$ with $`F_{Z_i}\sim F_{Y_i}`$ for both $`i`$. | [`partition_degrees_iff_positive`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/FamilyDegrees.lean#L26) |
| $`\beta^\ast\le\mathrm{cf}_{\Sigma_1}(\beta)`$ | There are two increasing families as below with $`G_i\sim F_{Y_i}`$ for both $`i`$. | [`prescribed_by_families_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/FamilyDegrees.lean#L47) |
| $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta^\ast`$ | There is a cover as below with $`F_{Y_i}\preceq I_i`$ and $`J_i\preceq F_{Y_i}`$ for both $`i`$. | [`low_partition_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/LowPrescribed.lean#L22) |

**Increasing families.** For $`i=0,1`$, the sets $`V_i(\xi)\in S_\beta`$, $`\xi\lt\beta^\ast`$, increase under inclusion and the map $`\xi\mapsto V_i(\xi)`$ has a prenex $`\Sigma_2(S_\beta)`$ graph. Require $`A\cap V_0(\xi)\cap V_1(\xi)=\varnothing`$ for each $`\xi`$. Put

```math
G_i(P)\iff P\subseteq A\ \land\ \exists \xi<\beta^\ast\, (P\subseteq V_i(\xi)).
```

**Covers.** Fix any $`C\in S_\beta`$ with $`C\subseteq A`$. Take $`\beta`$-r.e. sets $`O_0,O_1,R`$ covering $`A`$ with $`C\subseteq R\setminus(O_0\cup O_1)`$ ([`LowCover`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/LowCover.lean#L18)). A point of $`A`$ may receive color $`i`$ if it lies in $`O_i\cup R`$. Thus both colors are permitted on $`C`$.

Use the [same stages](Friedberg_Muchnik_Ordinal_Recursion/Splitting/LowWitness.lean#L24-L40) for the approximations $`T_t`$ to $`A\cap R`$ and $`V_{i,t}`$ to $`O_i`$. Choose a $`\Sigma_1(S_\beta)`$ injection $`j:S_\beta\to\beta^\ast`$ and an increasing $`\Sigma_1(S_\beta)`$ sequence of transitive sets in $`S_\beta`$ with union $`S_\beta`$, indexed by $`t\lt\mathrm{cf}_{\Sigma_1}(\beta)`$. Fix $`\Sigma_1`$ definitions of the graph of $`j`$ and of $`A,R,O_0,O_1`$. A point $`x`$ belongs to $`T_t`$ if and only if the $`t`$-th transitive set contains $`x`$ and witnesses for its value under $`j`$, for $`x\in A`$ and for $`x\in R`$. For $`V_{i,t}`$, replace the two membership tests by $`x\in O_i`$.

- $`I_i(P)`$ means $`P\subseteq A\setminus(O_{1-i}\cup R)`$ ([`LowCover.inner`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/LowCover.lean#L80)).
- $`J_i(P)`$ means $`P\subseteq A\cap(O_i\cup R)`$ and there are $`a\lt\mathrm{cf}_{\Sigma_1}(\beta)`$ and $`m\lt\beta^\ast`$ such that for every $`t\lt\mathrm{cf}_{\Sigma_1}(\beta)`$, the set $`P\cap(T_t\setminus(T_a\cup V_{i,t}))`$ admits an injection in $`S_\beta`$ into $`m`$ ([`LowCover.outer`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/LowCover.lean#L87)).

### Splitting above the half-jump

Suppose $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$ and $`A`$ is $`\beta`$-r.e. with $`D\lt_\beta A`$. Without prescribing the degrees of the parts, we can ask when some enumerable partition of $`A`$ realizes a nontrivial splitting of $`\deg_\beta A`$ with both degrees at least $`\mathbf{h}`$. Such a partition exists **if and only if** the applicable condition below holds. Both degrees are then strictly above $`\mathbf{h}`$, since the two factors are incomparable.

- If $`\beta^\ast\le\mathrm{cf}_{\Sigma_1}(\beta)`$, there must be two increasing families as above and $`\beta`$-r.e. sets $`B_0,B_1`$ with $`D\le_\beta B_i\lt_\beta A`$ and $`G_i\sim F_{B_i}`$ for both $`i`$. The pointwise union of the families must satisfy $`G\sim F_A`$, where $`G(P)`$ means that $`P\subseteq A`$ and $`P\subseteq V_0(\xi)\cup V_1(\xi)`$ for some $`\xi\lt\beta^\ast`$ ([`exists_partition_realizing_splitting_iff_families`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/FamilyDegrees.lean#L163)).
- If $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta^\ast`$, fix any $`C\in S_\beta`$ with $`C\subseteq A`$. There must be a cover as above with $`F_A\not\preceq J_i`$ for both $`i`$ and $`F_A\preceq I`$, where $`I`$ holds exactly on ordered pairs $`\langle U_0,U_1\rangle`$ satisfying $`I_0(U_0)`$ and $`I_1(U_1)`$ ([`exists_partition_realizing_splitting_iff_low_cover`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/LowPrescribed.lean#L42)).

## Examples

Here $`\aleph^L_\eta`$ is the infinite cardinal of index $`\eta`$ in the constructible universe, starting with $`\aleph^L_0=\omega`$. In the second example, $`\omega_1`$ is the first uncountable ordinal, which equals $`\omega_1^L`$ under $`V=L`$. Multiplication is ordinal multiplication.

| Level $`\beta`$ | $`\aleph^L_\omega\cdot\omega`$ | $`\aleph^L_{\omega_1}\cdot\omega`$ |
| --- | --- | --- |
| Additional hypothesis | None | $`V=L`$ |
| $`\beta^\ast`$ | $`\aleph^L_\omega`$ | $`\aleph^L_{\omega_1}`$ |
| $`\mathrm{cf}_{\Sigma_1}(\beta)`$ | $`\omega`$ | $`\omega`$ |
| $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)`$ | $`\omega`$ | $`\omega_1`$ |
| Identification of the cardinal | `AlephOmega.isAlephL` | `AlephOmegaOne.isAlephL` |
| Projectum and cofinalities | `AlephOmega.minima` | `AlephOmegaOne.minima` |

In both examples, `codedTable` is a five-place $`\Sigma_1(S_\beta)`$ relation. Fixing its first argument gives a four-place relation, and every proposed strong reduction occurs this way (`codedTable_spec`).

- **Equal cofinalities.** At the first level $`\mathrm{cf}_{\Sigma_1}(\beta)=\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)=\omega\lt\beta^\ast`$ without assuming $`V=L`$. The declaration `AlephOmega.disagreement_at_height` proves the [positive-input conclusion](#positive-inputs) for all sections of `codedTable`. The theorem `exists_level_with_full_support_disagreement` states that some level has both strict inequalities and this conclusion. Its statement leaves the relation between the two cofinalities unspecified.
- **Unequal cofinalities.** Under $`V=L`$, the second level satisfies $`\mathrm{cf}_{\Sigma_1}(\beta)=\omega\lt\omega_1=\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\lt\beta^\ast`$. Here `AlephOmegaOne.separation` gives two $`\beta`$-r.e. subsets of $`\beta^\ast`$, each containing $`0`$ and omitting $`1`$, that are strongly incomparable and weakly comparable. The same pair satisfies the positive-input conclusion for all sections of `codedTable`.

**Weak comparability at the second level.** Assuming $`V=L`$ and $`\beta=\aleph^L_{\omega_1}\cdot\omega`$, `AlephOmegaOne.compare` proves that **any two subsets of $`S_\beta`$** are weakly comparable. No enumerability hypothesis is needed. Friedman states weak comparability for subsets of $`\beta`$ immediately after [Fri81, Theorem 10, p. 35][comparison]. See also the discussion of Theorem 3 in [CF99, §II][negative].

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

The declaration `strong_iff_separate` proves equivalence with the two tests in [CF99, §II][reductions]. One tests $`P\subseteq X`$ and the other tests $`N\cap X=\varnothing`$, each using its own $`\Sigma_1`$ relation and the same oracle $`Y`$. Both `strong_iff_separate` and `Strong.weak` use only an empty set, singletons and binary unions (`SupportOps`). For $`S_\beta`$, `ops h` supplies these operations given `h : IsSuccLimit β`.

**Weak reducibility.** We write $`X\le_{w\beta}Y`$ if there are $`\Sigma_1`$ relations $`E_+,E_-\subseteq S_\beta^3`$ such that for all $`x\in S_\beta`$,

```math
\begin{aligned}
x\in X &\quad\Longleftrightarrow\quad \exists U,V\in S_\beta\ \bigl(E_+(x,U,V)\land H_Y(U,V)\bigr),\\
x\notin X &\quad\Longleftrightarrow\quad \exists U,V\in S_\beta\ \bigl(E_-(x,U,V)\land H_Y(U,V)\bigr).
\end{aligned}
```

The declaration `signed_iff_weak` combines the two tests into a single relation with an extra argument, as in [Fri80, p. 30][post]. Any two distinct tags suffice. Friedman uses $`0`$ for membership and $`1`$ for nonmembership.

**A related reducibility.** Chong and Mourad obtain incomparable $`\beta`$-r.e. sets for every limit ordinal $`\beta`$ under weak $`d\beta`$-reducibility [CM90, Theorem 2, p. 34][chong-mourad]. In their equations (3) and (4), the reduction fixes one enumeration of $`Y`$ for both tests. Each successful test requires $`U\subseteq Y^\sigma`$ at a single stage $`\sigma`$ that may depend on the input, together with $`V\cap Y=\varnothing`$. Restricting a strong reduction to singleton inputs gives weak reducibility (`Strong.weak`). The condition $`U\subseteq Y`$ in ordinary weak reducibility does not by itself supply such a stage. Thus the singleton argument alone does not establish strong incomparability of Chong and Mourad’s sets.

**Maass’s reducibility.** Maass proves that for every limit ordinal $`\beta`$ there are two $`\Sigma_1(L_\beta)`$ subsets of $`L_\beta`$ that are incomparable under his reducibility $`\le_i`$ ([Maa81, Definition 1.1, p. 28][maass-enumerability], [Theorem 7.1, p. 54][maass-post]). A set $`P\in L_\beta`$ is **i-finite** if and only if some bijection in $`L_\beta`$ maps $`P`$ onto an ordinal below the $`\Sigma_1`$ cofinality of $`\beta`$ computed over $`L_\beta`$ ([Maa81, Definition 1.5(b), p. 30][maass-cofinality], [Theorem 1.11, p. 32][maass-finite]).

For $`X,Y\subseteq L_\beta`$, put $`X_0=X`$ and $`X_1=L_\beta\setminus X`$. Then $`X\le_i Y`$ if and only if there is a single $`\Sigma_1(L_\beta)`$ relation $`W`$ such that for every i-finite $`P`$ and each $`j\in\{0,1\}`$, we have $`P\subseteq X_j`$ exactly when $`W(P,j,U,V)`$ holds for some i-finite sets $`U\subseteq Y`$ and $`V\subseteq L_\beta\setminus Y`$ [Maa81, Definition 4.2(c), p. 43][maass-invariant].

Strong reducibility over $`L_\beta`$ is defined as above with $`L_\beta`$ in place of $`S_\beta`$ throughout. For admissible $`\beta`$, it agrees with $`\le_i`$ [Maa81, p. 43][maass-invariant]. Maass observes that in general neither relation implies the other [Maa81, pp. 57–58][maass-comparison]. Thus Theorem 7.1 alone does not give strong incomparability over $`S_\beta`$ for every limit ordinal.

**Recursive regularity.** Let $`\gamma\lt\beta^\ast`$ and let $`f\colon\gamma\to\beta^\ast`$ be a total function whose graph and its complement in $`S_\beta^2`$ are both $`\Sigma_1`$. The projectum $`\beta^\ast`$ is recursively regular if every such function has bounded range [Fri80, p. 40][regularity]. That is, for each such $`f`$ there is a $`\delta\lt\beta^\ast`$ with $`f(i)\lt\delta`$ for all $`i\lt\gamma`$.

In the table, `h : IsSuccLimit β` expresses that $`\beta`$ is a nonzero limit ordinal. For the order-type entry we assume the two strict inequalities and $`P\in S_\beta`$, $`P\subseteq\beta^\ast`$.

| Notation | Lean expression |
| --- | --- |
| $`S_\beta`$ and its membership relation | `Obj β`, `Mem` |
| $`\varnothing`$ | `(ops h).empty` |
| $`0`$, $`1`$ | `zeroObj h`, `oneObj h` |
| $`X`$ is $`\beta`$-r.e. | `Native1 Mem X` |
| $`A\subseteq\beta^\ast`$ for $`A\subseteq S_\beta`$ | `∀ x, A x → Cut (projectum β) x` |
| $`\mathrm{otp}(P)=\beta^\ast`$ | `OrderType.length P = projectum β` |
| $`\beta^\ast`$ | `projectum β` |
| $`\mathrm{cf}_{\Sigma_1}(\beta)`$ | `sigmaOneCof β` (`recCof β β`) |
| $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)`$ | `projectumCof β` (`recCof β (projectum β)`) |
| $`H_X(P,N)`$ | `H Mem X P N` |
| $`X\le_\beta Y`$, $`X\le_{w\beta}Y`$ | `Strong Mem X Y`, `Weak Mem X Y` |
| Recursive regularity of $`\beta^\ast`$ | `RecRegular β` |
| $`\rho=\aleph^L_\eta`$ | `IsAlephL η ρ` |
| $`V=L`$ (every set belongs to a Jensen level) | `AlephOmegaOne.Constructible` (`AlephOmegaOne.constructible_iff`) |

## Build and verify

With Git and elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The [verification file](Verify.lean) checks selected theorem statements, confirms that the root imports every library module and audits the axiom dependencies of every local library declaration. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [Using the library](BUILD.md) for imports, the source index and kernel replay.

## References

- **Bai97.** Colin G. Bailey. *Relativized projecta and $`\beta`$-r.e. sets*. Archive for Mathematical Logic **36**(4–5), 289–296, 1997. [DOI][bailey].
- **CF99.** C. T. Chong and Sy D. Friedman. *Ordinal recursion theory*. In *Handbook of Computability Theory*, Studies in Logic and the Foundations of Mathematics **140**, 277–299, Elsevier, 1999. [DOI](https://doi.org/10.1016/S0049-237X(99)80025-1) · [Author version](https://arxiv.org/abs/math/9609203). Section and theorem references here follow the author version.
- **CM90.** C. T. Chong and K. J. Mourad. *Positive solutions to Post’s problem*. In *Recursion Theory Week*, Lecture Notes in Mathematics **1432**, 33–40, Springer, 1990. [DOI][chong-mourad] · [Publisher preview][dynamic].
- **Friedberg57.** Richard M. Friedberg. *Two recursively enumerable sets of incomparable degrees of unsolvability (solution of Post’s problem, 1944)*. Proceedings of the National Academy of Sciences **43**(2), 236–238, 1957. [DOI][friedberg] · [Full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC528418/).
- **Fri78.** Sy D. Friedman. *Negative solutions to Post’s problem, I*. In *Generalized Recursion Theory II*, Studies in Logic and the Foundations of Mathematics **94**, 127–133, North-Holland, 1978. [DOI](https://doi.org/10.1016/S0049-237X(08)70930-3) · [Author copy](https://www.logic.univie.ac.at/~dsyfriedman/papers/neg.solns.1.pdf).
- **Fri79.** Sy D. Friedman. *$`\beta`$-recursion theory*. Transactions of the American Mathematical Society **255**, 173–200, 1979. [DOI](https://doi.org/10.1090/S0002-9947-1979-0542876-7) · [Author copy][beta].
- **Fri80.** Sy D. Friedman. *Post’s problem without admissibility*. Advances in Mathematics **35**(1), 30–49, 1980. [DOI](https://doi.org/10.1016/0001-8708(80)90042-0) · [Author copy][post].
- **Fri81.** Sy D. Friedman. *Negative solutions to Post’s problem, II*. Annals of Mathematics **113**(1), 25–43, 1981. [DOI](https://doi.org/10.2307/1971132) · [Author copy](https://www.logic.univie.ac.at/~dsyfriedman/papers/neg.solns.2.pdf).
- **Fri82.** Sy D. Friedman. *The Turing degrees and the metadegrees have isomorphic cones*. In *Patras Logic Symposion*, Studies in Logic and the Foundations of Mathematics **109**, 145–157, North-Holland, 1982. [DOI](https://doi.org/10.1016/S0049-237X(08)71362-4) · [Author copy](https://www.logic.univie.ac.at/~dsyfriedman/papers/turing.meta.pdf).
- **FS77.** Sy D. Friedman and Gerald E. Sacks. *Inadmissible recursion theory*. Bulletin of the American Mathematical Society **83**(2), 255–256, 1977. [DOI](https://doi.org/10.1090/S0002-9904-1977-14289-4) · [Author copy](https://www.logic.univie.ac.at/~dsyfriedman/papers/joint.gerald.pdf).
- **J72.** R. Björn Jensen. *The fine structure of the constructible hierarchy*. Annals of Mathematical Logic **4**(3), 229–308, 1972. [DOI](https://doi.org/10.1016/0003-4843(72)90001-0) · [PDF][jensen].
- **Maa78.** Wolfgang Maass. *Inadmissibility, tame r.e. sets and the admissible collapse*. Annals of Mathematical Logic **13**(2), 149–170, 1978. [DOI](https://doi.org/10.1016/0003-4843(78)90002-5) · [Author copy](https://igi-web.tugraz.at/PDF/4.pdf).
- **Maa79.** Wolfgang Maass. *On $`\alpha`$- and $`\beta`$-recursively enumerable degrees*. Annals of Mathematical Logic **16**(3), 205–231, 1979. [DOI](https://doi.org/10.1016/0003-4843(79)90002-0) · [Author copy](https://igi-web.tugraz.at/PDF/9.pdf).
- **Maa81.** Wolfgang Maass. *Recursively invariant $`\beta`$-recursion theory*. Annals of Mathematical Logic **21**(1), 27–73, 1981. [DOI](https://doi.org/10.1016/0003-4843(81)90015-2) · [Author copy](https://igi-web.tugraz.at/PDF/13.pdf).
- **Muchnik56.** A. A. Muchnik. *On the unsolvability of the problem of reducibility in the theory of algorithms* (in Russian). Doklady Akademii Nauk SSSR **108**(2), 194–197, 1956. [Bibliographic record][muchnik].
- **Owi71.** James C. Owings, Jr. *A splitting theorem for simple $`\Pi^1_1`$ sets*. The Journal of Symbolic Logic **36**(3), 433–438, 1971. [DOI][owings].
- **Sac63.** Gerald E. Sacks. *On the degrees less than 0′*. Annals of Mathematics **77**(2), 211–231, 1963. [DOI][sacks-splitting].
- **Sac66.** Gerald E. Sacks. *Post’s problem, admissible ordinals, and regularity*. Transactions of the American Mathematical Society **124**(1), 1–23, 1966. [DOI][sacks-regular].
- **Sac90.** Gerald E. Sacks. *Higher Recursion Theory*. Springer, 1990. Cambridge reprint, 2017. [Chapter I][sacks-i] · [Chapter IX][sacks-ix].
- **Sho75a.** Richard A. Shore. *The irregular and non-hyperregular $`\alpha`$-r.e. degrees*. Israel Journal of Mathematics **22**(1), 28–41, 1975. [DOI][shore-irregular].
- **Sho75b.** Richard A. Shore. *Splitting an $`\alpha`$-recursively enumerable set*. Transactions of the American Mathematical Society **204**, 65–77, 1975. [DOI][shore].
- **SS72.** Gerald E. Sacks and Stephen G. Simpson. *The $`\alpha`$-finite injury method*. Annals of Mathematical Logic **4**(4), 343–367, 1972. [DOI][sacks-simpson].

[problem]: https://www.logic.univie.ac.at/~dsyfriedman/papers/neg.solns.2.pdf#page=20
[friedberg]: https://doi.org/10.1073/pnas.43.2.236
[muchnik]: https://www.ispras.ru/mathbib/pub/pub497.php
[jensen]: https://www.math.cmu.edu/users/laiken/papers/FineStructure.pdf
[syntax]: https://www.math.cmu.edu/users/laiken/papers/FineStructure.pdf#page=3
[levels]: https://www.math.cmu.edu/users/laiken/papers/FineStructure.pdf#page=16
[coincidence]: https://www.math.cmu.edu/users/laiken/papers/FineStructure.pdf#page=27
[beta]: https://www.logic.univie.ac.at/~dsyfriedman/papers/beta.rec.pdf
[minima]: https://www.logic.univie.ac.at/~dsyfriedman/papers/beta.rec.pdf#page=7
[bailey]: https://doi.org/10.1007/s001530050066
[chong-mourad]: https://doi.org/10.1007/BFb0086112
[dynamic]: https://page-one.springer.com/pdf/preview/10.1007/BFb0086112#page=2
[survey]: https://arxiv.org/pdf/math/9609203#page=13
[reductions]: https://arxiv.org/pdf/math/9609203#page=14
[post]: https://www.logic.univie.ac.at/~dsyfriedman/papers/posts.problem.without.admissibility.pdf
[questions]: https://www.logic.univie.ac.at/~dsyfriedman/papers/posts.problem.without.admissibility.pdf#page=19
[fs]: https://www.logic.univie.ac.at/~dsyfriedman/papers/joint.gerald.pdf#page=2
[high]: https://www.logic.univie.ac.at/~dsyfriedman/papers/beta.rec.pdf#page=24
[regular]: https://www.logic.univie.ac.at/~dsyfriedman/papers/posts.problem.without.admissibility.pdf#page=14
[comparison]: https://www.logic.univie.ac.at/~dsyfriedman/papers/neg.solns.2.pdf#page=12
[negative]: https://arxiv.org/pdf/math/9609203#page=16
[first]: https://www.logic.univie.ac.at/~dsyfriedman/papers/neg.solns.1.pdf#page=2
[regularity]: https://www.logic.univie.ac.at/~dsyfriedman/papers/posts.problem.without.admissibility.pdf#page=11
[half-jump]: https://www.logic.univie.ac.at/~dsyfriedman/papers/beta.rec.pdf#page=17
[tame]: https://igi-web.tugraz.at/PDF/4.pdf#page=7
[maass-partition]: https://igi-web.tugraz.at/PDF/4.pdf#page=13
[maass-definitions]: https://igi-web.tugraz.at/PDF/9.pdf#page=4
[maass-splitting]: https://igi-web.tugraz.at/PDF/9.pdf#page=10
[maass-enumerability]: https://igi-web.tugraz.at/PDF/13.pdf#page=2
[maass-cofinality]: https://igi-web.tugraz.at/PDF/13.pdf#page=4
[maass-finite]: https://igi-web.tugraz.at/PDF/13.pdf#page=6
[maass-invariant]: https://igi-web.tugraz.at/PDF/13.pdf#page=17
[maass-post]: https://igi-web.tugraz.at/PDF/13.pdf#page=28
[maass-comparison]: https://igi-web.tugraz.at/PDF/13.pdf#page=32
[cones]: https://www.logic.univie.ac.at/~dsyfriedman/papers/turing.meta.pdf#page=5
[numerical-splitting]: https://www.logic.univie.ac.at/~dsyfriedman/papers/turing.meta.pdf#page=6
[owings]: https://doi.org/10.2307/2269950
[sacks-splitting]: https://doi.org/10.2307/1970214
[sacks-simpson]: https://doi.org/10.1016/0003-4843(72)90004-6
[sacks-regular]: https://doi.org/10.1090/S0002-9947-1966-0201299-1
[sacks-i]: https://doi.org/10.1017/9781316717301.004
[sacks-ix]: https://doi.org/10.1017/9781316717301.014
[shore-irregular]: https://doi.org/10.1007/BF02757271
[shore]: https://doi.org/10.1090/S0002-9947-1975-0379154-1

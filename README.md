# Strong and weak reducibility in ordinal recursion theory

For every nonzero limit ordinal $`\beta`$, there are two $`\beta`$-recursively enumerable subsets of $`S_\beta`$ such that neither is strongly $`\beta`$-reducible to the other. This Lean 4 formalization gives a positive answer to [Friedman’s Problem 2][problem].

The classical Friedberg–Muchnik theorem gives two recursively enumerable sets of natural numbers of incomparable Turing degrees ([Friedberg57][friedberg], [Muchnik56][muchnik]). The ordinal analogue depends on which reducibility one uses.

## Friedman’s question

Fix a nonzero limit ordinal $`\beta=\omega\cdot\xi`$ and let $`S_\beta=J_\xi`$ in Jensen’s hierarchy [J72, §2][levels]. We allow finitely many parameters from $`S_\beta`$ in definitions over $`(S_\beta,\in)`$. A $`\Sigma_1(S_\beta)`$ relation is defined by a finite, possibly empty, block of unbounded existential quantifiers followed by a bounded formula. Since $`S_\beta`$ is closed under pairing, [`SigmaOne.packed`](Friedberg_Muchnik_Ordinal_Recursion/Definability/Witness.lean#L16-L37) reduces this block to a single existential quantifier as in [J72, §0][syntax]. A map is $`\Sigma_1(S_\beta)`$ if its graph is.

A set $`A\subseteq S_\beta`$ is **$`\beta`$-recursively enumerable** ($`\beta`$-r.e.) if it is $`\Sigma_1(S_\beta)`$. A set $`P`$ is **$`\beta`$-finite** if $`P\in S_\beta`$ [Fri80, p. 30][post]. For background on projecta and cofinalities, see [CF99, §II][survey].

- The **$`\Sigma_1`$-projectum** $`\beta^\ast`$ is the least $`\delta\le\beta`$ admitting a total injective $`\Sigma_1(S_\beta)`$ map $`\beta\to\delta`$.
- The **$`\Sigma_1`$ cofinality of $`\beta`$**, denoted by $`\mathrm{cf}_{\Sigma_1}(\beta)`$, is the least $`\delta\le\beta`$ admitting a total cofinal $`\Sigma_1(S_\beta)`$ map $`\delta\to\beta`$.
- The **$`\Sigma_1^\beta`$ cofinality of $`\beta^\ast`$**, denoted by $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)`$, is the least $`\delta\le\beta^\ast`$ admitting a total cofinal $`\Sigma_1(S_\beta)`$ map $`\delta\to\beta^\ast`$. The superscript $`\beta`$ indicates that definability is still over $`S_\beta`$.

**The domain bound.** [Fri79, p. 178][minima] bounds the domain by the target limit ordinal, here $`\beta^\ast`$ (`projectum_limit`). Allowing $`\delta\le\beta`$ gives the same minimum. The identity on $`\beta^\ast`$ is a cofinal $`\Sigma_1(S_\beta)`$ map, so the least such $`\delta`$ already satisfies $`\delta\le\beta^\ast`$. [`recCof_isLeast`](Friedberg_Muchnik_Ordinal_Recursion/Recursion/Minima.lean#L84-L93) proves this for every target $`\gamma\le\beta`$.

A **$`\beta`$-r.e. degree** is the equivalence class of a $`\beta`$-r.e. set under mutual [strong $`\beta`$-reducibility](#notation-and-definitions). Strong reducibility is reflexive and transitive (`Strong.refl`, `Strong.trans`), so it orders these degrees [Fri80, p. 30][post]. In [Fri81, Problem 2, p. 43][problem], Friedman asks whether there are incomparable $`\beta`$-r.e. degrees when

```math
\mathrm{cf}_{\Sigma_1}(\beta)<\beta^\ast,\qquad
\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)<\beta^\ast,\qquad
\mathrm{cf}_{\Sigma_1}(\beta)\ne\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast).
```

On the same page Friedman credits Harrington with the case $`\mathrm{cf}_{\Sigma_1}(\beta)=\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\lt\beta^\ast`$. The formalization includes a proof of this case.

Post’s problem as stated in [Fri80, p. 30][post] and [CF99, §II][reductions] asks for **weakly** incomparable $`\beta`$-r.e. sets. Strong reducibility implies weak reducibility (`Strong.weak`), so weak incomparability implies strong incomparability. The [second example](#examples) shows that the converse fails under $`V=L`$.

## Main results

All Lean declarations below are in the namespace `OrdinalRecursion`.

### New results

| Statement | Lean declaration |
| --- | --- |
| For every nonzero limit ordinal $`\beta`$ there are strongly incomparable $`\beta`$-r.e. subsets of $`S_\beta`$. In particular, this answers [Fri81, Problem 2][problem]. | `exists_strongly_incomparable` |
| If $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta^\ast`$ and $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\lt\beta^\ast`$, there are two $`\beta`$-r.e. subsets of $`\beta^\ast`$, each containing $`0`$ and omitting $`1`$, such that every proposed strong reduction in either direction fails on a [positive input](#positive-inputs) $`(P,\varnothing)`$ with $`P\in S_\beta`$, $`P\subseteq\beta^\ast`$ and $`\mathrm{otp}(P)=\beta^\ast`$. This holds whether or not the cofinalities are equal. | `exists_full_support_disagreement` |

The second theorem covers the case where both cofinalities are strictly below $`\beta^\ast`$. Otherwise, either $`\beta^\ast\le\mathrm{cf}_{\Sigma_1}(\beta)`$ or $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)=\beta^\ast`$, since $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)\le\beta^\ast`$ (`projectumCof_le`). In each of these cases the weak incomparability results below give strong incomparability.

A paper presenting these results and their proofs is in preparation.

### Lean proofs of known results

Friedman and Sacks announced both weak incomparability results in [FS77, Theorems 2 and 3, p. 256][fs], where they credit Theorem 3 to S. D. Friedman. The first row records the weak incomparability conclusion of [Fri79, Theorem 3.13][high], including equality. The second uses the characterization of [recursive regularity](#notation-and-definitions) proved in `recRegular_iff`.

| Statement | Lean declaration |
| --- | --- |
| If $`\beta^\ast\le\mathrm{cf}_{\Sigma_1}(\beta)`$, there are weakly incomparable $`\beta`$-r.e. subsets of $`S_\beta`$ [Fri79, Theorem 3.13, p. 195][high]. | `weak_incomparable_high` |
| The projectum $`\beta^\ast`$ is recursively regular if and only if $`\mathrm{cf}^{\beta}_{\Sigma_1}(\beta^\ast)=\beta^\ast`$. Under these equivalent conditions there are weakly incomparable $`\beta`$-r.e. subsets of $`\beta^\ast`$ [Fri80, Theorem 9, p. 43][regular]. | `regularity_and_weak_incomparability` |

The earlier negative solution in [Fri78, §1, p. 128][first] concerns weak comparability of $`\beta`$-r.e. sets at the $`\omega`$-th primitive-recursively closed ordinal above $`(\aleph_{\omega_1})^L`$. Both the index $`\omega_1^L`$ and the cardinal are computed in $`L`$. See the [second example](#examples) for the later comparison theorem.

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

## Splitting strong degrees

Write $`A\equiv_\beta B`$ for mutual strong reducibility. A strong degree is an equivalence class under $`\equiv_\beta`$. Its zero degree is the degree of $`\varnothing`$. The join is represented by
$`A\oplus B=(\{0\}\times A)\cup(\{1\}\times B)`$.
For an index $`i=\langle e,t\rangle`$, its section consists of the $`y`$ for which the universal evaluator accepts $`\langle t,y\rangle`$ at code $`e`$. Other indices have empty sections. The [universal diagonal](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Diagonal.lean) $`K`$ consists of the indices that belong to their own sections. Every $`\beta`$-r.e. set is strongly reducible to $`K`$.

A **nontrivial splitting** of a $`\beta`$-r.e. strong degree $`\mathbf{a}`$ is an equality $`\mathbf{a}=\mathbf{a}_0\vee\mathbf{a}_1`$ with $`\mathbf{a}_0,\mathbf{a}_1`$ both $`\beta`$-r.e. strong degrees strictly below $`\mathbf{a}`$. A degree admitting such a splitting is **join-reducible**. The two factors must be incomparable, since otherwise their join would equal the larger one.

For a set $`A\subseteq S_\beta`$, two $`\beta`$-r.e. sets $`X_0,X_1`$ give a nontrivial splitting of its degree exactly when

```math
X_0<_\beta A,\qquad X_1<_\beta A,\qquad A\equiv_\beta X_0\oplus X_1.
```

An **enumerable partition** of $`A`$ is a disjoint union $`A=X_0\sqcup X_1`$ into two $`\beta`$-r.e. sets. It **realizes a nontrivial splitting** of the degree of $`A`$ if the three displayed conditions hold. Whether such a partition exists can depend on the representative $`A`$. In Lean, [`NontrivialDegreeSplitting`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Criteria.lean) expresses the three conditions for $`\beta`$-r.e. sets and [`RealizesNontrivialSplitting`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Criteria.lean) also requires that they partition $`A`$.

A set $`A`$ is **regular** if $`A\cap P\in S_\beta`$ for every $`P\in S_\beta`$. It is **$`\beta`$-recursive** if both it and its complement in $`S_\beta`$ are $`\beta`$-r.e.

**The complete strong degree is join-reducible at every nonzero limit ordinal** ([`complete_degree_splits`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/SacksSplitting.lean)). The diagonal $`K`$ admits an enumerable partition realizing a nontrivial splitting of this degree exactly when

```math
\mathrm{cf}_{\Sigma_1}(\beta)<\beta\quad\text{or}\quad\beta^\ast=\beta.
```

If $`\beta^\ast\lt\beta=\mathrm{cf}_{\Sigma_1}(\beta)`$, every finite cover of $`K`$ by subsets of $`K`$ has a member that strongly computes $`K`$. More generally, suppose $`f:S_\beta\to S_\beta`$ is a total $`\Sigma_1(S_\beta)`$ map and $`K=f^{-1}(A)`$. If $`A=\bigcup_{i<n}X_i`$ with $`n\lt\omega`$, then $`K\le_\beta X_i`$ for some $`i\lt n`$ ([`preimage_finite_cover`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Cover.lean)). The sets $`X_i`$ need not be disjoint or definable. Some other representative of the complete degree admits an enumerable partition realizing a nontrivial splitting.

| Result | Declaration in [`OrdinalRecursion.Splitting`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/) |
| --- | --- |
| When an enumerable partition of $`K`$ can realize a nontrivial splitting | [`diagonal_realizes_splitting_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/SacksSplitting.lean) |
| The finite cover obstruction and the alternative representative | [`diagonal_finite_cover`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Cover.lean), [`diagonal_splitting_of_collection`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/RegularSplitting.lean) |
| If $`\mathrm{cf}_{\Sigma_1}(\beta)=\beta`$, every nonzero $`\beta`$-r.e. strong degree is join-reducible. | [`degree_splitting_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/RegularSplitting.lean) |
| Under the same hypothesis, a regular $`\beta`$-r.e. set admits an enumerable partition realizing a nontrivial splitting of its degree exactly when it is nonrecursive. If $`\beta^\ast=\beta`$, this holds for every $`\beta`$-r.e. set. | [`regular_realizes_splitting_iff` and `full_projectum_realizes_splitting_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/RegularSplitting.lean) |
| If $`\mathrm{cf}_{\Sigma_1}(\beta)=\beta`$, a regular $`\beta`$-r.e. set can be partitioned into two $`\beta`$-r.e. sets neither of which strongly computes a given nonrecursive $`\beta`$-r.e. set. | [`regular_avoidance`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/RegularSplitting.lean) |

**Permitted colors.** Consider a partition $`A=X_0\sqcup X_1`$ of a $`\beta`$-r.e. set. Coloring a point $`x\in A`$ with $`i`$ means putting it in $`X_i`$. Two possibly overlapping $`\beta`$-r.e. sets $`O_0,O_1`$ covering $`A`$ specify the permissions. Color $`i`$ is permitted at $`x`$ exactly when $`x\in O_i`$. The criteria [`exists_partition_realizing_splitting_iff` and `realization_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Criteria.lean) characterize, respectively, when an enumerable partition of $`A`$ can realize a nontrivial splitting of its degree and when the parts can have two prescribed strong degrees. Whenever the desired partition exists, one can choose the permissions so that **every** $`\beta`$-r.e. partition with $`X_i\subseteq O_i`$ has the required property.

Fix any $`W\in S_\beta`$ with $`W\subseteq A`$ admitting an injection in $`S_\beta`$ into some ordinal below $`\beta^\ast`$. The permissions can be chosen to allow both colors throughout $`W`$. For each $`E\in S_\beta`$ with $`E\subseteq W`$, a permitted $`\beta`$-r.e. partition can then be chosen with $`X_1\cap W=E`$ ([`NontrivialSplittingCondition.prescribe` and `RealizationCondition.prescribe`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Criteria.lean)).

**Deleting a subset.** Suppose $`A`$ is $`\beta`$-r.e., $`R\subseteq A`$, and $`P\mapsto P\cap R`$ is a total $`\Sigma_1(S_\beta)`$ map from $`S_\beta`$ to itself. Deleting $`R`$ preserves the degrees of both parts of every $`\beta`$-r.e. binary partition of $`A`$ exactly when both parts of every $`\beta`$-r.e. binary partition of $`R`$ have degree zero ([`deletion_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Deletion.lean)).

### Splitting above the half-jump

When $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$, there is a $`\beta`$-recursive set $`D`$ with $`K\le_{w\beta}D`$ and $`\varnothing<_\beta D<_\beta K`$. Its strong degree, the **half-jump**, is the greatest strong degree of a $`\beta`$-recursive set (`exists_half_jump`).

Under this same cofinality hypothesis, $`K`$ admits an enumerable partition realizing a nontrivial splitting of the complete degree with **both parts strictly above the half-jump** ([`diagonal_realizes_splitting_above_half_jump`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/SacksSplitting.lean)). The proof first constructs two strictly smaller degrees with complete join and then realizes them on disjoint parts of $`K`$.

Given any two $`\beta`$-r.e. sets $`Y_0,Y_1`$ with $`D\le_\beta Y_i`$, the diagonal has a $`\beta`$-r.e. partition $`K=X_0\sqcup X_1`$ with $`X_i\equiv_\beta Y_i`$. For this partition, $`K\le_\beta X_0\oplus X_1`$ holds exactly when $`Y_0\oplus Y_1\equiv_\beta K`$ (`diagonal_partitions_above_half_jump`). In particular, if both prescribed degrees equal the half-jump, then $`K\nleq_\beta X_0\oplus X_1`$.

Under the same cofinality hypothesis, every $`\beta`$-r.e. set has a $`\beta`$-r.e. partition with both parts strongly reducible to $`D`$ ([`partition_below_weak_oracle`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/PartitionBound.lean)).

### Prescribing the degrees of the parts

Suppose $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta`$ and $`A,Y_0,Y_1`$ are $`\beta`$-r.e. with $`D\lt_\beta A`$ and $`D\le_\beta Y_i`$ for both $`i`$. The question is whether there is a $`\beta`$-r.e. partition $`A=X_0\sqcup X_1`$ with $`X_i\equiv_\beta Y_i`$.

For each $`B\subseteq S_\beta`$, let $`F_B(P)`$ be the positive question $`P\subseteq B`$, with $`P\in S_\beta`$. For predicates on $`S_\beta`$, write $`F\preceq G`$ if some relation $`T`$ with a prenex $`\Sigma_2(S_\beta)`$ definition satisfies

```math
F(P)\iff\exists U\in S_\beta\,(T(P,U)\land G(U))
```

for every $`P\in S_\beta`$. Write $`F\sim G`$ if both comparisons hold ([`Offers` and `Equivalent`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/StrictOffers.lean)). The requested partition exists exactly when there is a $`\beta`$-r.e. partition $`A=Z_0\sqcup Z_1`$ with $`F_{Z_i}\sim F_{Y_i}`$ for both $`i`$. The proof may change the partition to obtain the prescribed degrees ([`partition_degrees_iff_positive`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/FamilyDegrees.lean)).

- If $`\beta^\ast\le\mathrm{cf}_{\Sigma_1}(\beta)`$, an equivalent condition is the existence of two families $`(V_i(\xi))_{\xi\lt\beta^\ast}`$ of members of $`S_\beta`$, each increasing under inclusion and with a prenex $`\Sigma_2(S_\beta)`$ graph. They must satisfy $`A\cap V_0(\xi)\cap V_1(\xi)=\varnothing`$ at every index. For each $`i`$, the predicate “$`P\subseteq A`$ and $`P\subseteq V_i(\xi)`$ for some $`\xi\lt\beta^\ast`$” must be equivalent under $`\sim`$ to $`F_{Y_i}`$ ([`prescribed_by_families_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/FamilyDegrees.lean)).
- If $`\mathrm{cf}_{\Sigma_1}(\beta)\lt\beta^\ast`$, [`low_partition_iff`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/LowPrescribed.lean) gives a criterion using [`LowCover`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/LowCover.lean). For any fixed $`C\in S_\beta`$ with $`C\subseteq A`$, one may require the cover to reserve $`C`$ for either color. The requested partition exists exactly when some such cover satisfies both comparisons for each $`i`$, namely $`F_{Y_i}\preceq\mathrm{inner}_i`$ and $`\mathrm{outer}_i\preceq F_{Y_i}`$, where `inner` and `outer` are the predicates defined from the cover in that module.

### Two examples above the half-jump

**Projectum and cofinality equal to $`\omega`$.** Suppose $`\beta^\ast=\mathrm{cf}_{\Sigma_1}(\beta)=\omega\lt\beta`$. Every $`\beta`$-r.e. strong degree strictly above the half-jump splits into two strictly smaller $`\beta`$-r.e. strong degrees, both strictly above the half-jump ([`Numerical.above_half`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/NumericalSplitting.lean)). **Every** $`\beta`$-r.e. strong degree from the half-jump to the complete degree, including both endpoints, has a $`\beta`$-r.e. representative contained in $`\omega`$ ([`numerical_representatives`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/NumericalRange.lean)).

This interval is order-isomorphic to the Turing degrees of sets computably enumerable in $`R'`$ and computing $`R'`$, for a $`\beta`$-recursive oracle $`R\subseteq\omega`$. The half-jump corresponds to $`R'`$ and the complete degree to $`R''`$ ([`Numerical.degree_range`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/NumericalRange.lean)).

**The ordinal $`\beta=\aleph^L_{\omega_1^L}\cdot\omega`$.** Both cardinals are computed in $`L`$. No assumption of $`V=L`$ is needed. An enumerable partition of $`K`$ realizes a nontrivial splitting of the complete degree with both parts strictly above the half-jump ([`Friedman.diagonal_realizes_splitting`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/FriedmanSplitting.lean)).

Write $`\mathbf{h}`$ for the half-jump and $`\mathbf{k}`$ for the degree of $`K`$. There are $`\beta`$-r.e. strong degrees $`\mathbf{y},\mathbf{x}`$ satisfying

```math
\mathbf{h} < \mathbf{y} < \mathbf{x} < \mathbf{k}.
```

The higher degree $`\mathbf{x}`$ is **join-irreducible** among all $`\beta`$-r.e. strong degrees. If $`\mathbf{x}=\mathbf{u}\vee\mathbf{v}`$ for such degrees $`\mathbf{u},\mathbf{v}`$, then $`\mathbf{x}=\mathbf{u}`$ or $`\mathbf{x}=\mathbf{v}`$. Neither factor is required to compute the half-jump.

The lower degree $`\mathbf{y}`$ has three $`\beta`$-r.e. representatives with distinct properties.

1. Every $`\beta`$-r.e. binary partition of the first has comparable parts.
2. The second has a $`\beta`$-r.e. partition into incomparable parts strictly above $`\mathbf{h}`$ whose join is strictly below $`\mathbf{y}`$. No enumerable partition of this representative realizes a nontrivial splitting of $`\mathbf{y}`$.
3. The third admits an enumerable partition realizing a nontrivial splitting of $`\mathbf{y}`$ with both parts strictly above $`\mathbf{h}`$.

[`Friedman.intermediate_with_three_partitions`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/LevelSplitting.lean) proves these conclusions for the same pair $`\mathbf{y}\lt\mathbf{x}`$. In the construction, [`Friedman.Levels.level_split`](Friedberg_Muchnik_Ordinal_Recursion/Splitting/LevelSplitting.lean) splits the lower degree by partitioning a cofinal set of infinite cardinals of $`L`$ below $`\aleph^L_{\omega_1^L}`$ into two cofinal sets.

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

**A related reducibility.** Chong and Mourad obtain incomparable $`\beta`$-r.e. sets for every limit ordinal $`\beta`$ under weak $`d\beta`$-reducibility [CM90, Theorem 2, p. 34][dynamic]. In their equations (3) and (4), the reduction fixes one enumeration of $`Y`$ for both tests. Each successful test requires $`U\subseteq Y^\sigma`$ at a single stage $`\sigma`$ that may depend on the input, together with $`V\cap Y=\varnothing`$. Restricting a strong reduction to singleton inputs gives weak reducibility (`Strong.weak`). The condition $`U\subseteq Y`$ in ordinary weak reducibility does not by itself supply such a stage.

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

- **CF99.** C. T. Chong and Sy D. Friedman. *Ordinal recursion theory*. In *Handbook of Computability Theory*, Studies in Logic and the Foundations of Mathematics **140**, 277–299, Elsevier, 1999. [DOI](https://doi.org/10.1016/S0049-237X(99)80025-1) · [Author version](https://arxiv.org/abs/math/9609203). Section and theorem references here follow the author version.
- **CM90.** C. T. Chong and K. J. Mourad. *Positive solutions to Post’s problem*. In *Recursion Theory Week*, Lecture Notes in Mathematics **1432**, 33–40, Springer, 1990. [DOI](https://doi.org/10.1007/BFb0086112) · [Publisher preview][dynamic].
- **Friedberg57.** Richard M. Friedberg. *Two recursively enumerable sets of incomparable degrees of unsolvability (solution of Post’s problem, 1944)*. Proceedings of the National Academy of Sciences **43**(2), 236–238, 1957. [DOI][friedberg] · [Full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC528418/).
- **Fri78.** Sy D. Friedman. *Negative solutions to Post’s problem, I*. In *Generalized Recursion Theory II*, Studies in Logic and the Foundations of Mathematics **94**, 127–133, North-Holland, 1978. [DOI](https://doi.org/10.1016/S0049-237X(08)70930-3) · [Author copy](https://www.logic.univie.ac.at/~dsyfriedman/papers/neg.solns.1.pdf).
- **Fri79.** Sy D. Friedman. *$`\beta`$-recursion theory*. Transactions of the American Mathematical Society **255**, 173–200, 1979. [DOI](https://doi.org/10.1090/S0002-9947-1979-0542876-7) · [Author copy][beta].
- **Fri80.** Sy D. Friedman. *Post’s problem without admissibility*. Advances in Mathematics **35**(1), 30–49, 1980. [DOI](https://doi.org/10.1016/0001-8708(80)90042-0) · [Author copy][post].
- **Fri81.** Sy D. Friedman. *Negative solutions to Post’s problem, II*. Annals of Mathematics **113**(1), 25–43, 1981. [DOI](https://doi.org/10.2307/1971132) · [Author copy](https://www.logic.univie.ac.at/~dsyfriedman/papers/neg.solns.2.pdf).
- **FS77.** Sy D. Friedman and Gerald E. Sacks. *Inadmissible recursion theory*. Bulletin of the American Mathematical Society **83**(2), 255–256, 1977. [DOI](https://doi.org/10.1090/S0002-9904-1977-14289-4) · [Author copy](https://www.logic.univie.ac.at/~dsyfriedman/papers/joint.gerald.pdf).
- **J72.** R. Björn Jensen. *The fine structure of the constructible hierarchy*. Annals of Mathematical Logic **4**(3), 229–308, 1972. [DOI](https://doi.org/10.1016/0003-4843(72)90001-0) · [PDF][jensen].
- **Muchnik56.** A. A. Muchnik. *On the unsolvability of the problem of reducibility in the theory of algorithms* (in Russian). Doklady Akademii Nauk SSSR **108**(2), 194–197, 1956. [Bibliographic record][muchnik].

[problem]: https://www.logic.univie.ac.at/~dsyfriedman/papers/neg.solns.2.pdf#page=20
[friedberg]: https://doi.org/10.1073/pnas.43.2.236
[muchnik]: https://www.ispras.ru/mathbib/pub/pub497.php
[jensen]: https://www.math.cmu.edu/users/laiken/papers/FineStructure.pdf
[syntax]: https://www.math.cmu.edu/users/laiken/papers/FineStructure.pdf#page=3
[levels]: https://www.math.cmu.edu/users/laiken/papers/FineStructure.pdf#page=16
[beta]: https://www.logic.univie.ac.at/~dsyfriedman/papers/beta.rec.pdf
[minima]: https://www.logic.univie.ac.at/~dsyfriedman/papers/beta.rec.pdf#page=7
[dynamic]: https://page-one.springer.com/pdf/preview/10.1007/BFb0086112#page=2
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

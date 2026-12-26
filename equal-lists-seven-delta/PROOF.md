# Proof

Let $G=(V,E)$ be a finite simple graph with maximum degree at most $\Delta$, let $q\ge 7\Delta$, and let $L(v)$ be a list of $q$ colours for each vertex $v$. Write $N$ for the number of proper colourings from these lists and $P$ for the number when all lists are equal. We show $N\ge P$. If $\Delta=0$, both are $q^{|V|}$, so let $\Delta\ge1$.

**Idea.** Write the number of colourings as a sum over families of disjoint connected blocks. Slide from equal lists to the given lists with a parameter $t\in[0,1]$. Along the way, each edge whose lists differ gives a gain, larger blocks may give a loss, and the gain wins because $q$ is large compared with the degree.

## 1. The block sum

For $B\subseteq V$ with $|B|\ge2$ let

$$a(B)=\sum_{T}(-1)^{|T|},\qquad y_B=1-\frac{1}{q}\Bigl|\bigcap_{v\in B}L(v)\Bigr|\in[0,1],$$

where $T$ runs over the sets of edges inside $B$ that connect all of $B$. We call $y_B$ the damage of $B$. For equal lists every damage is 0. For $W\subseteq V$ and $0\le t\le1$ let

$$Z_t(W)=\sum_{\lbrace B_1,\dots,B_r\rbrace }\ \prod_{i=1}^r a(B_i) q^{1-|B_i|} (1-t y_{B_i}),$$

over all families of disjoint subsets of $W$ with at least two elements each. The empty family contributes 1.

**Lemma 1.** $Z_1(V)=N/q^{|V|}$ and $Z_0(V)=P/q^{|V|}$.

*Proof.* Colour each vertex uniformly at random from its list. By inclusion-exclusion, the probability that the colouring is proper is the sum over $S\subseteq E$ of $(-1)^{|S|}$ times the probability that every edge of $S$ has equal ends. This probability is the product, over the components $B$ of $S$ with at least two vertices, of $|\bigcap_{v\in B}L(v)|/q^{|B|}=q^{1-|B|}(1-y_B)$. Group the sets $S$ by their components. For equal lists all $y_B$ are 0. ∎

## 2. Two facts about blocks

**Lemma 2.** If $\tau$ is a tree that spans $B$, then $y_B\le\sum_{e\in\tau}y_e$.

*Proof.* Build $\tau$ edge by edge. If $U$ is the current vertex set and the next edge is $e=vw$ with $v\in U$, then $\bigcap_{u\in U}L(u)$ and $L(v)\cap L(w)$ are both subsets of $L(v)$, which has $q$ elements. So their intersection has at least $q(1-y_U)+q(1-y_e)-q$ elements, that is, $y_{U\cup\lbrace w\rbrace }\le y_U+y_e$. ∎

**Lemma 3.** $|a(B)|$ is at most the number of trees in $G$ that span $B$.

*Proof.* We prove it for the connected spanning edge sets of any multigraph $H$, by induction on the number of edges. A single vertex without edges gives $1\le1$. If $H$ has a loop, adding or removing the loop pairs the edge sets with opposite signs, so $a(H)=0$. If $H$ is disconnected, both numbers are 0. If $e$ is a bridge, then $a(H)=-a(H/e)$, and $H$ and $H/e$ have equally many spanning trees. Otherwise $a(H)=a(H-e)-a(H/e)$, and the number of spanning trees of $H$ is the sum of those of $H-e$ and $H/e$. ∎

## 3. Counting trees

Put $b=1.7$ and $z=b/q$. For a tree $\tau$ in $G$, $|\tau|$ is its number of edges.

**Lemma 4.**

- (A) For each vertex $v$, the sum of $z^{|\tau|}$ over trees $\tau$ that contain $v$ and have at least one edge is at most $1-1/b$.
- (B) For each edge $e$, the sum of $z^{|\tau|-1}$ over trees $\tau$ that contain $e$ and have at least two edges is at most $1$.

*Proof.* Let $f=\sqrt2$. Since $q\ge7\Delta$,

$$(1+zf)^\Delta\le e^{\Delta zf}\le e^{1.7\sqrt2/7}\lt 1.4099\lt f.$$

Let $A_h$ be the largest value, over all vertices $w$ and edges $e'$ at $w$, of the sum of $z^{|\tau|}$ over trees $\tau$ that contain $w$, avoid $e'$ and reach distance at most $h$ from $w$ inside $\tau$. The one-vertex tree is included. Such a tree is determined by its branches at $w$, so $A_0=1$ and $A_h\le(1+zA_{h-1})^{\Delta-1}$. By induction $A_h\le f$.

(A) With the one-vertex tree included, the sum is at most $(1+zf)^\Delta\lt 1.4099$, and $0.4099\lt 1-1/1.7=0.4117\ldots$

(B) Removing $e$ leaves one tree at each end of $e$, both avoiding $e$. So the sum including $\tau=e$ is at most $f^2=2$. Subtract the term 1 for $\tau=e$. ∎

## 4. Removing a vertex

**Lemma 5.** For $v\in W\subseteq V$ and $0\le t\le1$ we have $Z_t(W)\ge\frac1b Z_t(W\setminus v)\gt 0$.

*Proof.* Induction on $|W|$, with $Z_t(\emptyset)=1$. Split the families by the block that contains $v$:

$$Z_t(W)=Z_t(W\setminus v)+\sum_{v\in B\subseteq W,\ |B|\ge2}a(B) q^{1-|B|}(1-t y_B) Z_t(W\setminus B).$$

By induction, removing the other $|B|-1$ vertices of $B$ from $W\setminus v$ one at a time gives $Z_t(W\setminus B)\le b^{|B|-1}Z_t(W\setminus v)$. With Lemma 3, the absolute value of the sum is at most $Z_t(W\setminus v)$ times the sum of $(b/q)^{|\tau|}$ over trees $\tau$ that contain $v$ and have at least one edge. By (A) this is at most $(1-1/b) Z_t(W\setminus v)$. ∎

## 5. The count does not drop

**Theorem.** $\frac{d}{dt}Z_t(V)\ge0$ for $0\le t\le1$. Hence $N\ge P$.

*Proof.* Differentiating the block sum gives

$$\frac{d}{dt}Z_t(V)=-\sum_{|B|\ge2}a(B) q^{1-|B|} y_B Z_t(V\setminus B).$$

An edge $e$ is a block with $a=-1$, so it contributes the gain $\frac{y_e}{q}Z_t(V\setminus e)\ge0$.

Now let $|B|\ge3$. Lemmas 3 and 2 give $|a(B)| y_B\le\sum_\tau\sum_{e\in\tau}y_e$, over the trees $\tau$ that span $B$. For $e$ inside $B$, Lemma 5 gives $Z_t(V\setminus B)\le b^{|B|-2}Z_t(V\setminus e)$. Since $|\tau|=|B|-1$, we have $q^{1-|B|}b^{|B|-2}=\frac1q(b/q)^{|\tau|-1}$. Collecting the terms by edge,

$$\frac{d}{dt}Z_t(V)\ \ge\ \sum_{e\in E}\frac{y_e}{q} Z_t(V\setminus e)\Bigl(1-\sum_{\tau\ni e,\ |\tau|\ge2}(b/q)^{|\tau|-1}\Bigr)\ \ge\ 0$$

by (B). So $Z_1(V)\ge Z_0(V)$, and Lemma 1 finishes the proof. ∎

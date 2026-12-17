# Existential-Positive Sparsification of Partially Reflexive Monadically Dependent Graph Classes

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/pilipczuk79-ep-sparsification-conj13>
- **Source problem:** arXiv:2601.15890
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We resolve affirmatively the Existential Positive Sparsification Conjecture of M\"ahlmann and Siebertz (`arXiv:2601.15890`, Conjecture~1.6) and establish a five-way characterization for all classes of finite partially reflexive undirected graphs: a class $\cC$ is semi-ladder-free, irreflexive-clique-free, and monadically dependent if and only if no existential-positive ($\ep$) formula has the monadic non-equality-property on $\cC$, if and only if $\cC$ is an $\ep$-transduction of a nowhere dense class of irreflexive (simple), reflexive, or partially reflexive graphs. In the forward direction, a single fixed non-copying, symmetric, equality-free, negation-free $\ep$-interpretation recovers $\cC$ identically from a nowhere dense class of simple graphs and from its reflexive closure. As corollaries, we strengthen M\"ahlmann and Siebertz's preservation theorem (Theorem~1.8) to include irreflexive-clique-freeness, and show that every co-matching-free monadically stable class of simple graphs is structurally nowhere dense, reducing the general Sparsification Conjecture to first-order transducibility from co-matching-free monadically stable classes. Both forward sparsification and the converse refutation of the monadic non-equality-property are purely finite and self-contained, relying solely on finite hypergraph Ramsey's theorem, an equality-free $2$-level positive CNF poset at a single realizability threshold, and a fixed $4$-sort height-colored host graph.

## Introduction and Main Results

First-order (FO) transductions organize graph classes into a logical hierarchy whose sparse core consists of the *nowhere dense* classes of Ne\v{s}et\v{r}il and Ossona de Mendez~\cite{NOdM12} and whose dense boundary is *monadic dependence*. Within monadic dependence, the half-graph-free fragment coincides with *monadic stability*~\cite{BS85,NOdMPRS21}, and the *Sparsification Conjecture*~\cite{OdM21,Pil25} predicts that every monadically stable class of graphs is *structurally nowhere dense*, i.e., an FO-transduction of a nowhere dense class. Refining this landscape, M\"ahlmann and Siebertz~\cite{MS26} studied the *semi-ladder-free* (half-graph-free and co-matching-free~\cite{FPST19}) fragment of monadic dependence through the lens of *existential-positive* ($\ep$) transductions. They proposed the *Existential Positive Sparsification Conjecture*~\cite[Conjecture~1.6]{MS26}, asserting that every semi-ladder-free, monadically dependent class of finite reflexive graphs is an $\ep$-transduction of a nowhere dense class of reflexive graphs. They proved the converse preservation of semi-ladder-freeness and monadic dependence~\cite[Theorem~1.8]{MS26}, characterized the semi-ladder-free fragment via the monadic non-equality-property~\cite[Theorems~1.11--1.12]{MS26}, and confirmed the conjecture in all special cases where general sparsification was known~\cite[Theorem~1.10]{MS26} (bounded shrub-depth, linear clique-width, clique-width, twin-width, and merge-width), where sparsified preimages can be realized as subgraphs via width decompositions.

In the general nowhere dense regime, subgraph decompositions are unavailable and standard model-theoretic routes invoke infinite models, compactness, or indiscernible dichotomies. We overcome this barrier by constructing, for every $(H_{t_0},\overline{M}_{t_0},K_{c_0}^{\mathrm{irrefl}})$-free monadically dependent class $\cC$, a fixed $4$-sort auxiliary host graph $H_{\mathrm{simp}}(G)$ encoding the Hasse diagram of $k^*$-realizable subsets definable by an equality-free $2$-level positive CNF $\theta(y;\bar{z})$ at a *single* finite realizability threshold $k^*$. All four biclique bounds on $H_{\mathrm{simp}}(G)$ follow from one downward-induction Family Lemma, direct nowhere-denseness of $\{H_{\mathrm{simp}}(G):G\in\cC\}$ follows from finite hypergraph Ramsey's theorem and an elementary no-coding bound via an $(L_{\mathrm{sub}}-1)$-subdivision pullback, and height-coloring the poset yields an equality-free, negation-free $\ep$-interpretation that acts identically on $H_{\mathrm{simp}}(G)$ and its reflexive closure.

### Conventions and notation

All graphs in this note are finite; we follow~\cite[\S2]{MS26} for standard transduction terminology and pin our conventions concisely. A *partially reflexive undirected graph* (simply a *graph*) is a pair $G=(V(G),E_G)$ with finite vertex set $V(G)$ and symmetric relation $E_G\subseteq V(G)^2$. Write $N_G(u):=\{w\in V(G):E_G(u,w)\}$ and $[m]:=\{1,\dots,m\}$ (with $0\notin[m]$). A graph $G$ is *reflexive* if $E_G(v,v)$ holds for all $v\in V(G)$, and *irreflexive* (*simple*) if $\neg E_G(v,v)$ holds for all $v\in V(G)$. Its reflexive closure and underlying simple graph are
\[
  G^{\mathrm{refl}} := \bigl(V(G),\, E_G \cup \{(v,v):v\in V(G)\}\bigr),
  \qquad
  G^{\mathrm{simp}} := \bigl(V(G),\, E_G \setminus \{(v,v):v\in V(G)\}\bigr).
\]
For integers $t,c\ge 1$, a graph $G$ contains a *semi-induced half-graph $H_t$* (resp.\ *semi-induced co-matching $\overline{M*_t$}) if there exist disjoint $t$-element subsets $\{a_1,\dots,a_t\},\{b_1,\dots,b_t\}\subseteq V(G)$ such that $E_G(a_i,b_j)\iff i\le j$ (resp.\ $E_G(a_i,b_j)\iff i\neq j$) for all $i,j\in[t]$, and an *induced irreflexive clique $K_c^{\mathrm{irrefl*}$} if there exist $v_1,\dots,v_c\in V(G)$ such that $E_G(v_i,v_j)\iff i\neq j$ on $[c]$ (so excluding $K_1^{\mathrm{irrefl}}$ is equivalent to reflexivity). A class $\cC$ is *half-graph-free*, *co-matching-free*, or *irreflexive-clique-free* if it excludes $H_{t_0}$, $\overline{M}_{t_0}$, or $K_{c_0}^{\mathrm{irrefl}}$ for some fixed $t_0,c_0\ge 1$, and *semi-ladder-free* if it is both half-graph-free and co-matching-free.

For a finite set $\Sigma$ of unary color predicates, let $\Gamma_\Sigma(G)$ denote all $\Sigma$-expansions $G^+$ of $G$. A *simple interpretation* $\sI=(\nu(x),\eta(x,y))$ over $\{E\}\cup\Sigma$ with symmetric $\eta$ maps $G^+$ to $(\nu(G^+),\{(u,w)\in\nu(G^+)^2 : G^+\models\eta(u,w)\})$, and a (non-copying) *FO-transduction* is $\sT=\sI\circ\Gamma_\Sigma$, writing $\sT(\cD):=\bigcup_{H\in\cD}\sT(H)$ and saying $\cC$ is a transduction of $\cD$ when $\cC\subseteq\sT(\cD)$. (Allowing $c$-copying FO-transductions yields the identical notions of monadic dependence, monadic stability, and structural nowhere denseness, and Theorem~(thm:mnep-refute) extends to $c$-copying $\ep$-transductions directly by pigeonholing copy profiles.) A formula is *existential positive* ($\ep$) if it is built from positive atoms ($E(\cdot,\cdot)$, $P(\cdot)$, $u=v$) using only $\wedge,\vee,\exists$ (no $\neg$, no $\forall$), and *equality-free* if it omits $u=v$ atoms; $\sT$ is an *$\ep$-transduction* when $\nu,\eta$ are $\ep$-formulas. A class $\cC$ is *monadically dependent* if it does not FO-transduce all finite simple graphs, and *monadically stable* if it does not FO-transduce all bipartite half-graphs. An FO formula $\phi(\bar{x},\bar{y})$ over colored graphs ($|\bar{x}|=|\bar{y}|=t$) has the *monadic non-equality-property (MNEP)* on $\cC$ if for every $n\in\N$ there exist $G\in\cC$, a coloring $G^+$, and $\bar{a}_1,\dots,\bar{a}_n\in V(G)^t$ with $G^+\models\phi(\bar{a}_i,\bar{a}_j)\iff i\neq j$ on $[n]$. A simple graph $F$ is a *depth-$r$ minor* ($r\ge 0$) of a simple graph $H$ if $V(H)$ contains pairwise disjoint connected branch sets $(B_v)_{v\in V(F)}$, each of radius $\le r$ in $H[B_v]$, with an $H$-edge between $B_u$ and $B_w$ whenever $\{u,w\}\in E(F)$; a class $\cD$ of graphs is *nowhere dense* if for every $r\ge 0$ there exists $M(r)\in\N$ such that $K_{M(r)}$ is not a depth-$r$ minor of $H^{\mathrm{simp}}$ for any $H\in\cD$.

**Theorem (5-Way Characterization of $\ep$-Sparsification).** 
For every class $\cC$ of finite partially reflexive undirected graphs, the following five statements are equivalent:

  
- $\cC$ is semi-ladder-free, irreflexive-clique-free, and monadically dependent.
  
- No $\ep$-formula has the monadic non-equality-property on $\cC$.
  
- $\cC$ is an $\ep$-transduction of a nowhere dense class $\cH_{\mathrm{simp}}$ of irreflexive (simple) undirected graphs via a fixed non-copying, symmetric, equality-free, negation-free $\ep$-interpretation $(\nu,\eta)$.
  
- $\cC$ is an $\ep$-transduction of the nowhere dense class $\cH_{\mathrm{simp}}^{\mathrm{refl}}$ of reflexive undirected graphs via the exact same $\ep$-interpretation $(\nu,\eta)$.
  
- $\cC$ is an $\ep$-transduction of a nowhere dense class of partially reflexive undirected graphs.

Note that the equivalence $(1)\Leftrightarrow(2)$ in Theorem~(thm:main) was previously established by M\"ahlmann and Siebertz~\cite[Theorem~1.12]{MS26} via subflip-flatness and a positive normal form; our proof derives $(5)\Rightarrow(2)$ directly by finite Ramsey theory and closes the full cycle via $(1)\Rightarrow(3),(4)$. Specializing to reflexive classes ($c_0=1$) and extracting the converse and simple-graph consequences yields three immediate corollaries.

**Corollary (Existential Positive Sparsification Conjecture; {\cite[Conjecture~1.6).** {MS26}}]
For every class $\cC$ of finite reflexive undirected graphs, the following are equivalent:

  
- $\cC$ is semi-ladder-free and monadically dependent;
  
- $\cC$ is an $\ep$-transduction of a nowhere dense class of reflexive graphs;
  
- $\cC$ is an $\ep$-transduction of a nowhere dense class of irreflexive (simple) graphs;
  
- $\cC$ is an $\ep$-transduction of a nowhere dense class of partially reflexive graphs.

**Corollary (Strengthening of {\cite[Theorem~1.8).** {MS26}}]
For every nowhere dense class $\cD$ of finite partially reflexive undirected graphs, every $\ep$-transduction of $\cD$ is semi-ladder-free, irreflexive-clique-free, and monadically dependent.

**Corollary (Co-Matching-Free Sparsification and Reduction of {\cite[Conjecture~3).** {Pil25}}]
Every co-matching-free monadically stable class $\cC_{\mathrm{simp}}$ of finite simple undirected graphs is structurally nowhere dense (via a non-copying FO-transduction). Consequently, the Sparsification Conjecture~\cite{OdM21,Pil25} holds if and only if every monadically stable class of simple graphs is FO-transducible from a co-matching-free monadically stable class of simple graphs.

**Remark (Elementary self-containedness and formal verification).** 
Forward sparsification ($(1)\Rightarrow(3),(4)$ and Corollary~(cor:cf-sc)) and the converse MNEP refutation ($(5)\Rightarrow(2)$, Theorem~(thm:mnep-refute)) use *only* finite hypergraph Ramsey's theorem~\cite{Ram30}. Direction $(5)\Rightarrow(1)$ invokes Adler and Adler~\cite{AA14} (nowhere dense simple classes are monadically dependent), and $(2)\Rightarrow(1)$ invokes M\"ahlmann and Siebertz~\cite[Corollary~7.3]{MS26} in one line solely for monadic dependence. The companion computer-checked Lean formalization verifies Conjecture~1.6 of~\cite{MS26} (Corollary~(cor:ep-conj), $(1)\Rightarrow(2)$) together with the general partially reflexive forward direction $(1)\Rightarrow(4)$ on the reflexive host class using only standard axioms; the simultaneous irreflexive-host instantiation $(1)\Rightarrow(3)$, the elementary MNEP refutation (Theorem~(thm:mnep-refute)), the converse implications of Theorem~(thm:main), and Corollaries~(cor:preservation)--(cor:cf-sc) are established in prose below.

### Organization

Section~(sec:ramsey) records the two finite Ramsey tools needed throughout. Section~(sec:poset) defines the equality-free $2$-level positive CNF $\theta$ and proves the single-threshold Family Lemma and biclique bounds. Section~(sec:host) establishes the finite no-coding lemma, constructs the $4$-sort host $H_{\mathrm{simp}}(G)$, and proves its direct nowhere-denseness. Section~(sec:converse) gives the elementary MNEP refutation and concludes the proofs of Theorem~(thm:main) and Corollaries~(cor:ep-conj)--(cor:cf-sc).

## Finite Ramsey Preliminaries

For integers $r,C,M\ge 1$, let $R^{(r)}_C(M)$ denote the least integer $N$ such that every $C$-coloring of $\binom{[N]}{r}$ admits a monochromatic $M$-subset~\cite{Ram30}, writing $R_C(M):=R^{(2)}_C(M)$. For a linear order $(I,<)$ and $\bar{a}=(a_1,\dots,a_\ell)\in I^\ell$, let $\otp(\bar{a})$ denote its order type, represented by the unique surjection $\pi:[\ell]\to[p]$ ($1\le p\le\ell$) satisfying $a_s=u_{\pi(s)}$ where $u_1<\dots<u_p$ are the distinct entries of $\bar{a}$.

**Lemma (Multi-Dimensional Bipartite Ramsey).** 
For integers $c,\ell,m\ge 1$, set $N:=R_{\mathrm{bip}}(m;c,\ell):=R^{(2\ell)}_{c^{\ell^{2\ell}}}(2m+2\ell)$. For any linear orders $(I,<)$ and $(J,<)$ of size $N$ and any $f:I^\ell\times J^\ell\to[c]$, there exist subsets $I'\subseteq I$ and $J'\subseteq J$ of size $m$ on which $f(\bar{a},\bar{b})$ depends solely on $(\otp(\bar{a}),\otp(\bar{b}))$.

**Proof.** 
Write $I=\{i_1<\dots<i_N\}$ and $J=\{j_1<\dots<j_N\}$, and let $\cP_\ell$ be the set of surjections $\pi:[\ell]\to[p]$ ($1\le p\le\ell$), so $|\cP_\ell|\le\ell^\ell$. Color each $S=\{s_1<\dots<s_{2\ell}\}\in\binom{[N]}{2\ell}$ by $\chi(S)\in[c]^{\cP_\ell\times\cP_\ell}$ whose $(\pi,\sigma)$-entry ($\operatorname{im}(\pi)=[p]$, $\operatorname{im}(\sigma)=[q]$) is
\[
  f\bigl((i_{s_{\pi(1)}},\dots,i_{s_{\pi(\ell)}}),\,(j_{s_{2\ell-q+\sigma(1)}},\dots,j_{s_{2\ell-q+\sigma(\ell)}})\bigr).
\]
Extract a $\chi$-monochromatic subset $H=\{h_1<\dots<h_{2m+2\ell}\}\subseteq[N]$ and set $I':=\{i_{h_1},\dots,i_{h_m}\}$ and $J':=\{j_{h_{m+2\ell+1}},\dots,j_{h_{2m+2\ell}}\}$. Any $\bar{a}\in(I')^\ell$ (distinct indices $u_1<\dots<u_p$, surjection $\pi$) and $\bar{b}\in(J')^\ell$ (distinct indices $v_1<\dots<v_q$, surjection $\sigma$) satisfy $0\le 2\ell-p-q\le 2\ell-2$, so padding $(u_1,\dots,u_p)$ and $(v_1,\dots,v_q)$ with $h_{m+1},\dots,h_{m+2\ell-p-q}$ forms $S\in\binom{H}{2\ell}$ whose $\chi(S)_{(\pi,\sigma)}$-entry equals $f(\bar{a},\bar{b})$.

We next record a quantitative self-contained version of the bipartite distinct-fiber dichotomy of Ding, Oporowski, Oxley, and Vertigan~\cite{DOOV96}.

**Lemma (Quantitative Bipartite Fiber Dichotomy; cf.\ {\cite{DOOV96}}).** 
For $N\ge 1$, set $T:=R_4(N+1)$. Whenever $R\subseteq A\times B$ satisfies $|A|\ge 2^T$ and has pairwise distinct fibers $N_R(a):=\{b\in B:R(a,b)\}$ ($a\in A$), there exist $a_1,\dots,a_N\in A$, $b_1,\dots,b_N\in B$, and ${\sim}\in\{=,\neq,\le,>\}$ such that $R(a_i,b_j)\iff i\sim j$ for all $i,j\in[N]$.

**Proof.** 
Set $A_0:=A$. For $r=1,\dots,T$: since $|A_{r-1}|\ge 2^{T-r+1}\ge 2$, choose $b_r\in B$ splitting $A_{r-1}$ into nonempty $A_{r-1}^+:=\{a\in A_{r-1}:R(a,b_r)\}$ and $A_{r-1}\setminus A_{r-1}^+$; let $A_r$ be the larger half ($|A_r|\ge 2^{T-r}$), pick $a_r$ from the other half, and set $\varepsilon_r:=\ind[R(a_r,b_r)]$. For $1\le r<s\le T$, $a_s\in A_r$ forces $\ind[R(a_s,b_r)]=1-\varepsilon_r$. Coloring $\{r<s\}\in\binom{[T]}{2}$ by $(\varepsilon_r,\ind[R(a_r,b_s)])\in\{0,1\}^2$ yields $r_1<\dots<r_{N+1}$ of constant color $(\varepsilon,\delta)$. Keeping $r_1,\dots,r_N$ (using $r_{N+1}$ to pin $\varepsilon_{r_N}=\varepsilon$) gives $=,\neq,\le,>$ for $(\varepsilon,\delta)=(1,0),(0,1),(1,1),(0,0)$, respectively.

## The Equality-Free CNF Poset and Single-Threshold Biclique Bounds

Fix forbidden sizes $t_0,c_0\ge 1$ and define the explicit finite constants
\begin{align*}
  L &:= 3t_0 - 1, & M_{\mathrm{neq}} &:= 2t_0 + c_0 - 2, & N_0 &:= R_2\bigl(\max(L+1,\,M_{\mathrm{neq}})\bigr), \\
  Q_0 &:= R_{L-1}(L+1) - 1, & K &:= (L-1)Q_0, & M_{\max} &:= (Q_0-1)(L-1), \\
  L_\theta &:= R_{Q_0}\bigl(R_{L-1}(2L)\bigr), & d &:= L_\theta - 1.
\end{align*}
For all $t_0,c_0\ge 1$, these satisfy $L\ge 2$, $M_{\mathrm{neq}}\ge 1$, $N_0\ge\max(M_{\mathrm{neq}},6)$, $Q_0\ge R_1(3)-1=2$, $K\ge 2$, $M_{\max}\ge 1$, $L_\theta\ge 2L\ge 4$, and $d\ge 3$.

To work freely with parameter tuples without tracking vertex collisions, we first lift the disjoint semi-induced prohibitions to arbitrary sequences of vertices at explicit constant overhead.

**Lemma (Arbitrary-Tuple Obstruction Bounds).** 
In every $(H_{t_0},\overline{M}_{t_0},K_{c_0}^{\mathrm{irrefl}})$-free graph $G$:

  
- no $a_1,\dots,a_L,b_1,\dots,b_L\in V(G)$ satisfy $E_G(a_i,b_j)\iff i\le j$ on $[L]$;
  
- no $u_1,\dots,u_{M_{\mathrm{neq}}},v_1,\dots,v_{M_{\mathrm{neq}}}\in V(G)$ satisfy $E_G(u_i,v_j)\iff i\neq j$ on $[M_{\mathrm{neq}}]$;
  
- no $u_1,\dots,u_{N_0},v_1,\dots,v_{N_0}\in V(G)$ satisfy $\neg E_G(u_i,v_i)$ for all $i\in[N_0]$ and $E_G(u_j,v_i)$ for all $1\le i<j\le N_0$.

**Proof.** 
For (1), suppose $E_G(a_i,b_j)\iff i\le j$ on $[L]$. All $a_i$ are distinct ($E_G(a_i,b_i)\wedge\neg E_G(a_{i'},b_i)$ for $i<i'$) and all $b_j$ are distinct ($\neg E_G(a_{j'},b_j)\wedge E_G(a_{j'},b_{j'})$ for $j<j'$). At most one $i\in[L]$ satisfies $a_i=b_i$, because $a_i=b_i$ and $a_{i'}=b_{i'}$ ($i<i'$) would yield $E_G(a_{i'},b_i)=E_G(a_i,b_{i'})$ by symmetry, impossible. Hence $J:=\{i\in[L]:a_i\neq b_i\}$ has $|J|\ge 3t_0-2$. Placing an undirected edge $\{i,j\}$ on $J$ whenever $a_i=b_j$ or $a_j=b_i$ gives maximum degree $\le 2$ ($3$-colorable), yielding an independent set $I\subseteq J$ of size $\lceil(3t_0-2)/3\rceil=t_0$ whose disjoint sides $\{a_i:i\in I\}$ and $\{b_j:j\in I\}$ semi-induce $H_{t_0}$, contradiction.

For (2), suppose $E_G(u_i,v_j)\iff i\neq j$ on $[M_{\mathrm{neq}}]$. All $u_i$ are distinct and all $v_j$ are distinct. On $I_{\mathrm{eq}}:=\{i\in[M_{\mathrm{neq}}]:u_i=v_i\}$, $\{u_i:i\in I_{\mathrm{eq}}\}$ induces $K_{|I_{\mathrm{eq}}|}^{\mathrm{irrefl}}$, so $|I_{\mathrm{eq}}|\le c_0-1$ and $J:=[M_{\mathrm{neq}}]\setminus I_{\mathrm{eq}}$ has $|J|\ge 2t_0-1$. Directing $i\to j$ on $J$ whenever $u_i=v_j$ gives $\deg^+,\deg^-\le 1$ with no directed $2$-path $i\to j\to k$ ($i\neq k$, since $u_i=v_j\wedge u_j=v_k$ gives $E_G(v_j,u_j)=E_G(u_i,v_k)=1$, contradicting $\neg E_G(u_j,v_j)$). Every underlying component on $J$ therefore has $\le 2$ vertices ($2$-colorable), yielding an independent set $I\subseteq J$ of size $\lceil(2t_0-1)/2\rceil=t_0$ semi-inducing $\overline{M}_{t_0}$, contradiction.

For (3), set $m:=\max(L+1,M_{\mathrm{neq}})$ and $2$-color $\{i<j\}\in\binom{[N_0]}{2}$ by $\ind[E_G(u_i,v_j)]$. A $1$-monochromatic $i_1<\dots<i_m$ gives $E_G(u_{i_r},v_{i_s})\iff r\neq s$, contradicting~(2); a $0$-monochromatic $i_1<\dots<i_m$ gives $E_G(v_{i_p},u_{i_{q+1}})\iff p\le q$ on $[L]$, contradicting~(1).

A semi-ladder-free graph can have unbounded VC-dimension only in ways controlled by finite unions and intersections of neighborhoods; the next definition packages these into an equality-free $2$-level positive CNF of width $L-1$ and $Q_0$ clauses, filtered by $k$-realizability. For $\bar{z}=(z_{r,i})_{r\in[Q_0],\,i\in[L-1]}\in V(G)^K$ and $k\ge 1$, set
\begin{align*}
  \theta(y;\bar{z}) &:\equiv \bigwedge_{r=1}^{Q_0}\bigvee_{i=1}^{L-1} E_G(z_{r,i},y), \\
  \sigma_k(\bar{z}) &:\equiv \exists y\,\theta(y;\bar{z}) \;\wedge\; \forall y_1\dots\forall y_k\,\exists^{\ge k} a\in V(G)\,\bigwedge_{s=1}^k\bigl(E_G(a,y_s)\leftrightarrow\theta(y_s;\bar{z})\bigr).
\end{align*}
For $X\subseteq V(G)$, write $\Real_k(X)$ when $X\neq\emptyset$ and for every $Y\subseteq V(G)$ with $1\le |Y|\le k$ at least $k$ vertices $a\in V(G)$ satisfy $N_G(a)\cap Y = X\cap Y$. Thus $G\models\sigma_k(\bar{z})\iff\Real_k(\theta(G;\bar{z}))$, and $\Real_k(X)$ implies $\Real_{k'}(X)$ for $k'\le k$. Write $\bar{z}\sim_\theta\bar{z}':\equiv\forall y\,(\theta(y;\bar{z})\leftrightarrow\theta(y;\bar{z}'))$ and $\cS^{(k)}(G):=\{\theta(G;\bar{z}):\bar{z}\in V(G)^K,\,G\models\sigma_k(\bar{z})\}$.

**Lemma (Off-Diagonal Ladder Index, Chain Height, and Universal-Set Representability).** 
Let $G$ be any $(H_{t_0},\overline{M}_{t_0},K_{c_0}^{\mathrm{irrefl}})$-free graph.

  
- No $\bar{z}^{(1)},\dots,\bar{z}^{(L_\theta)}\in V(G)^K$ and $y_1,\dots,y_{L_\theta}\in V(G)$ satisfy $\theta(y_j;\bar{z}^{(i)})$ for all $1\le i<j\le L_\theta$ and $\neg\theta(y_j;\bar{z}^{(i)})$ for all $1\le j<i\le L_\theta$, nor with $<$ and $>$ swapped (regardless of the diagonal $i=j$). Consequently, every strict inclusion chain $\emptyset\neq X_1\subsetneq\dots\subsetneq X_h$ of $\theta$-definable subsets of $V(G)$ satisfies $h\le d$.
  
- For every $k\ge L$, if $\Real_k(V(G))$ holds, then $V(G)=\bigcup_{i=1}^p N_G(a_i)$ for some $p\in[L-1]$ and vertices $a_1,\dots,a_p\in V(G)$, and hence $V(G)\in\cS^{(k)}(G)$.

**Proof.** 
For (1), reversing $i\mapsto L_\theta+1-i$ on parameters and points simultaneously reduces the swapped pattern to the first. Assuming the first, color each pair $1\le j<i\le L_\theta$ by the least $r\in[Q_0]$ with $\bigwedge_{s=1}^{L-1}\neg E_G(z^{(i)}_{r,s},y_j)$ to extract $i_1<\dots<i_M$ ($M=R_{L-1}(2L)$) monochromatic in $r^*$; then color each $1\le u<w\le M$ by the least $s\in[L-1]$ with $E_G(z^{(i_u)}_{r^*,s},y_{i_w})$ to extract $u_1<\dots<u_{2L}$ monochromatic in $s^*$. Because $2p-1\neq 2q$, the vertices $a'_p:=z^{(i_{u_{2p-1}})}_{r^*,s^*}$ and $b'_q:=y_{i_{u_{2q}}}$ ($p,q\in[L]$) never inspect the diagonal and satisfy $E_G(a'_p,b'_q)\iff 2p-1<2q\iff p\le q$, contradicting Lemma~(lem:tuple-bounds)(1). Any strict chain $\emptyset\neq X_1\subsetneq\dots\subsetneq X_h$ yields $y_1\in X_1$ and $y_p\in X_p\setminus X_{p-1}$ ($p\ge 2$) with $y_p\in X_q\iff p\le q$ (the swapped pattern), forcing $h\le L_\theta-1=d$.

For (2), assume $\Real_k(V(G))$ ($k\ge L$), so $V(G)\neq\emptyset$, and pick $b_1\in V(G)$. Iteratively for $j=1,2,\dots$: given $b_1,\dots,b_j$ ($j\le L\le k$), $\Real_k(V(G))$ on $\{b_1,\dots,b_j\}$ supplies $a_j\in V(G)$ adjacent to $b_1,\dots,b_j$. If $\bigcup_{i=1}^j N_G(a_i)=V(G)$, stop with $p=j$ (padding $z_{r,i}:=a_{\min(i,p)}$ defines $V(G)$ via $\theta$); otherwise choose $b_{j+1}\in V(G)\setminus\bigcup_{i=1}^j N_G(a_i)$. Reaching $j=L$ yields $E_G(a_{L+1-i},b_{L+1-q})\iff i\le q$ on $[L]$, contradicting Lemma~(lem:tuple-bounds)(1).

**Corollary (1D Fiber Matching Extraction).** 
For any $(H_{t_0},\overline{M}_{t_0},K_{c_0}^{\mathrm{irrefl}})$-free graph $G$, $k\ge M_{\mathrm{neq}}$, and $N\ge 1$, put $S_{\mathrm{fib}}(N):=2^{R_4(\max(N,L_\theta,M_{\mathrm{neq}})+1)}$. Every family of at least $S_{\mathrm{fib}}(N)$ distinct sets in $\cS^{(k)}(G)$ contains $X_1,\dots,X_N$ and vertices $x_1,\dots,x_N\in V(G)$ such that $x_j\in X_i\iff i=j$ for all $i,j\in[N]$.

**Proof.** 
Apply Lemma~(lem:fiber-dichotomy) to the membership relation $x\in X$ at size $\max(N,L_\theta,M_{\mathrm{neq}})$. Lemma~(lem:theta-props)(1) rules out $\le$ and $>$; if $\neq$ occurred, applying $\Real_k(X_i)$ ($k\ge M_{\mathrm{neq}}$) to $\{x_1,\dots,x_{M_{\mathrm{neq}}}\}$ would violate Lemma~(lem:tuple-bounds)(2).

All four biclique bounds on the auxiliary host graph share a single obstruction mechanism: too many locally realizable sets containing a common seed $W$ without collapsing onto a single $\cS^{(k)}(G)$-set let us greedily grow a bounded-width CNF approximation whose clause-and-literal potential cannot exceed $M_{\max}$.

**Lemma (Single-Threshold Family Lemma).** 
Let $G$ be $(H_{t_0},\overline{M}_{t_0},K_{c_0}^{\mathrm{irrefl}})$-free, $k\ge\max(Q_0+L-1,\,N_0+1)$, $T:=k^{M_{\max}+1}$, and $B(P):=k^{M_{\max}-P+1}$ (so $B(0)=T$ and $B(M_{\max}+1)=1$). No family $(F_m)_{m\in[T]}$ of subsets of $V(G)$ and nonempty set $W\subseteq\bigcap_{m=1}^T F_m$ can simultaneously satisfy:

  
- [\textnormal{(A)}] *Matching:* for every $m\in[T]$ and $Y\subseteq V(G)$ with $1\le |Y|\le k$, some $a\in V(G)$ satisfies $N_G(a)\cap Y = F_m\cap Y$;
  
- [\textnormal{(B)}] *Rigidity:* for every $X\in\cS^{(k)}(G)$ with $W\subseteq X$, at most one $m\in[T]$ satisfies $X\subseteq F_m$;
  
- [\textnormal{(C)}] *Rarity:* for every $Y\subseteq V(G)$ ($1\le |Y|\le k$) and $Z\subseteq Y$, if fewer than $k$ vertices $a\in V(G)$ satisfy $N_G(a)\cap Y=Z$, then fewer than $k$ indices $m\in[T]$ satisfy $F_m\cap Y=Z$.

**Proof.** 
Fix $w_0\in W$. Call a tuple $\bigl(I,r,(\bar{a}^{(s)},\bar{b}^{(s)})_{s=1}^r,(c_t)_{t=1}^r\bigr)$ a *valid state of potential $P$* if $I\subseteq[T]$ has $|I|\ge B(P)$, $0\le r\le Q_0-1$, $1\le p_s\le L-1$, $P=\sum_{s=1}^r p_s\le M_{\max}$, and---setting $C_s:=\bigcup_{i=1}^{p_s} N_G(a^{(s)}_i)$ and $X:=\bigcap_{s=1}^r C_s$ ($X:=V(G)$ when $r=0$)---the following hold: (i)~$b^{(s)}_j\in F_m$ and $c_t\notin F_m$ for all $m\in I$; (ii)~$E_G(a^{(s)}_i,b^{(s)}_j)\iff i\ge j$ on $[p_s]$; and (iii)~$c_t\in C_s\iff s<t$ on $[r]$. We show by downward induction on $P\in[0,M_{\max}]$ that no valid state of potential $P$ exists (ruling out the initial state $r=P=0$, $I=[T]$). Since $P>M_{\max}$ is impossible, it suffices to derive from any valid state of potential $P$ either a contradiction or a valid state of potential $P+1$. Put $B':=B(P+1)\ge 1$, so $|I|\ge kB'$. Every test set invoked below is nonempty of size $\le\max(Q_0+L-1,N_0)\le k$, so~(A) matches any $F_{m_0}$ ($m_0\in I$) on it. We define two potential-raising moves on any $I'\subseteq I$ with $|I'|\ge B'$:

\smallskip
\noindent*Move \textup{Expand*$(s,b)$} ($s\in[r]$, $b\in(\bigcap_{m\in I'}F_m)\setminus C_s$): Match $F_{m_0}$ ($m_0\in I'$) on $\{b^{(s)}_1,\dots,b^{(s)}_{p_s},b,c_1,\dots,c_s\}$ via $a^{(s)}_{p_s+1}\in V(G)$ and set $b^{(s)}_{p_s+1}:=b$. This extends~(ii) and preserves~(iii) because $c_t\notin F_{m_0}$ for $t\le s$. If $p_s=L-1$, reversing $[L]$ contradicts Lemma~(lem:tuple-bounds)(1); otherwise $p_s\leftarrow p_s+1$ produces a valid state of potential $P+1$ on $I'$.

\smallskip
\noindent*Move \textup{AddClause*$(c)$} ($W\subseteq X$, $c\in X\setminus\bigcup_{m\in I'}F_m$): Set $c_{r+1}:=c$, $b^{(r+1)}_1:=w_0$, match $F_{m_0}$ ($m_0\in I'$) on $\{w_0,c_1,\dots,c_{r+1}\}$ via $a^{(r+1)}_1\in V(G)$, and set $C_{r+1}:=N_G(a^{(r+1)}_1)$. If $r+1=Q_0$, putting $c_{Q_0+1}:=w_0\in X\cap C_{Q_0}$ gives $c_t\in C_s$ for all $1\le s<t\le Q_0+1=R_{L-1}(L+1)$; coloring $\{s<t\}$ by the least $i\in[p_s]\subseteq[L-1]$ with $E_G(a^{(s)}_i,c_t)$ extracts $s_1<\dots<s_{L+1}$ monochromatic in $i^*$, so $E_G(a^{(s_q)}_{i^*},c_{s_{\ell+1}})\iff q\le\ell$ on $[L]$, contradicting Lemma~(lem:tuple-bounds)(1). Otherwise $r\leftarrow r+1$ produces a valid state of potential $P+1$ on $I'$.

\smallskip
We now branch on the current approximation $X$. If $W\not\subseteq X$, then $r\ge 1$ and some $w^*\in W$ misses some $C_s$; applying \textup{Expand}$(s,w^*)$ with $I'=I$ ($|I|\ge kB'\ge B'$) finishes this case.

Suppose next that $W\subseteq X$ and $X\notin\cS^{(k)}(G)$. Since $W\neq\emptyset$, we have $X\neq\emptyset$, and $\Real_k(X)$ must fail (for $r=0$ by Lemma~(lem:theta-props)(2) since $k\ge L$; for $r\ge 1$ because padding each $C_s$ to $L-1$ literals and repeating $C_1$ to $Q_0$ clauses defines $X$ via $\theta$). Hence some $Y\subseteq V(G)$ ($1\le |Y|\le k$) has $Z:=X\cap Y$ matched by fewer than $k$ vertices of $G$. By~(C), $I_1:=\{m\in I:F_m\cap Y\neq Z\}$ satisfies $|I_1|\ge kB'-k+1$, so by pigeonhole over $y\in Y$ there exist $y^*\in Y$ and $I'\subseteq I_1$ with $|I'|\ge\lceil(kB'-k+1)/k\rceil=B'$ such that $y^*\in F_m\triangle X$ for every $m\in I'$. If $y^*\notin X$, then $X\neq V(G)$ gives $r\ge 1$ and $y^*\in(\bigcap_{m\in I'}F_m)\setminus C_s$ for some $s\in[r]$, so \textup{Expand}$(s,y^*)$ applies; if $y^*\in X$, then $y^*\in X\setminus\bigcup_{m\in I'}F_m$, so \textup{AddClause}$(y^*)$ applies.

Finally, suppose $W\subseteq X$ and $X\in\cS^{(k)}(G)$. By~(B), $I^{(0)}:=\{m\in I:X\not\subseteq F_m\}$ satisfies $|I^{(0)}|\ge kB'-1\ge (N_0-1)B'+1$ (using $k\ge N_0+1$ and $B'\ge 1$). Iteratively for $j=1,\dots,N_0$: pick $m_j\in I^{(j-1)}$ and $v_j\in X\setminus F_{m_j}$, and match $F_{m_j}$ on $\{v_1,\dots,v_j\}$ via $u_j\in V(G)$. By construction of $I^{(j-1)}$ below, $v_i\in F_{m_j}$ for all $i<j$, so $E_G(u_j,v_i)$ holds for $i<j$ while $\neg E_G(u_j,v_j)$. Reaching $j=N_0$ contradicts Lemma~(lem:tuple-bounds)(3); for $j<N_0$, if at least $B'$ indices $m\in I^{(j-1)}\setminus\{m_j\}$ satisfy $v_j\notin F_m$, passing to those indices $I'$ and applying \textup{AddClause}$(v_j)$ finishes the step, and otherwise $I^{(j)}:=\{m\in I^{(j-1)}\setminus\{m_j\}:v_j\in F_m\}$ satisfies $|I^{(j)}|\ge |I^{(j-1)}|-B'$, maintaining $|I^{(N_0-1)}|\ge |I^{(0)}|-(N_0-1)B'\ge 1$.

**Corollary (Single-Threshold Biclique-Freeness and Residual Colorability).** 
For any $(H_{t_0},\overline{M}_{t_0},K_{c_0}^{\mathrm{irrefl}})$-free graph $G$ and $k\ge\max(Q_0+L-1,\,N_0+1)$, put $\cS(G):=\cS^{(k)}(G)$ and $T:=k^{M_{\max}+1}$, and define:
\begin{align*}
  I_{\min}(G) &:= \bigl\{(w,X)\in V(G)\times\cS(G) : w\in X \wedge \neg\exists Y\in\cS(G)\,(w\in Y\subsetneq X)\bigr\}, \\
  H_{\mathrm{cov}}(G) &:= \bigl\{(Y,X)\in\cS(G)^2 : Y\subsetneq X \wedge \neg\exists Z\in\cS(G)\,(Y\subsetneq Z\subsetneq X)\bigr\}, \\
  E_{\mathrm{res}}(G) &:= \bigl\{(u,w)\in E_G : \neg\exists X\in\cS(G)\,(w\in X\subseteq N_G(u))\bigr\}, \\
  J_{\max}(G) &:= \bigl\{(u,X)\in V(G)\times\cS(G) : X\subseteq N_G(u) \wedge \neg\exists X'\in\cS(G)\,(X\subsetneq X'\subseteq N_G(u))\bigr\}.
\end{align*}
Then: \textup{(1)}~$I_{\min}(G)$ is $K_{1,T}$-free; \textup{(2)}~$H_{\mathrm{cov}}(G)$ is $K_{2,T}$-free; \textup{(3)}~$E_{\mathrm{res}}(G)$ is $K_{T,1}$-free, so the underlying simple residual graph $(V(G),E_{\mathrm{res}}^{\mathrm{offdiag}}(G))$ is $(2T-2)$-degenerate and properly $(2T-1)$-colorable; and \textup{(4)}~$J_{\max}(G)$ is $K_{T,2}$-free.

**Proof.** 
Apply Lemma~(lem:family) with $W=\{w\}$ in~(1) and~(3), and $W=Z_0\cup Z_1$ for distinct (hence incomparable) $Z_0,Z_1\in\cS(G)$ in~(2) and~(4). In~(1) and~(2), take $F_m=X_m\in\cS(G)$ pairwise distinct: $\Real_k(X_m)$ gives~(A) and guarantees zero matching indices in~(C), while $W\subseteq X\subseteq X_m$ forces $X=X_m$ by minimality or covering (noting $Z_0\subsetneq X$ in~(2)), giving~(B). In~(3) and~(4), take $F_m=N_G(u_m)$ for distinct $u_m\in V(G)$: $a=u_m$ gives~(A) and distinctness of $u_m$ gives~(C), while $W\subseteq X\subseteq N_G(u_m)$ is ruled out by the definition of $E_{\mathrm{res}}$ or maximality in $J_{\max}$, giving~(B). In~(3), every vertex has at most $T-1$ incoming off-diagonal $E_{\mathrm{res}}$-arcs, so every nonempty $U\subseteq V(G)$ satisfies $2|E_{\mathrm{res}}^{\mathrm{offdiag}}[U]|\le (2T-2)|U|$, and greedy coloring uses at most $2T-1$ colors.

## Finite No-Coding, the 4-Sort Host, and Direct Nowhere-Denseness

To rule out deep shallow clique minors inside the Hasse host without compactness, we first rule out two-dimensional grids of distinct $\theta$-definable sets indexed by disjoint blocks of parameter coordinates.

**Lemma (Elementary Finite No-Coding).** 
For every $(H_{t_0},\overline{M}_{t_0},K_{c_0}^{\mathrm{irrefl}})$-free, monadically dependent class $\cC$, there exist $k_0=k_0(\cC)\ge M_{\mathrm{neq}}$ and $M_0=M_0(\cC)\ge 3$ such that for every partition $(\mathrm{Const},\Xi,\mathrm{Zeta})$ of $[K]$, no $G\in\cC$ admits $\bar{c}_0\in V(G)^{|\mathrm{Const}|}$, $(\bar{\xi}_u)_{u=1}^{M_0}\subseteq V(G)^{|\Xi|}$, and $(\bar{\zeta}_v)_{v=1}^{M_0}\subseteq V(G)^{|\mathrm{Zeta}|}$ whose $M_0^2$ sets $X_{u,v}:=\theta(G;\bar{c}_0,\bar{\xi}_u,\bar{\zeta}_v)$ are pairwise distinct and all belong to $\cS^{(k_0)}(G)$.

**Proof.** 
Define the symmetric, non-copying, equality-free $\ep$-transduction $\cT_{\mathrm{sub}}=(U_L,\eta_{\mathrm{sub}})\circ\Gamma_{\{U_L,U_R,U_D,U_E\}}$ with $\eta_{\mathrm{sub}}(x,x'):\equiv\psi_{\mathrm{sub}}(x,x')\vee\psi_{\mathrm{sub}}(x',x)$ and
\begin{align*}
  \psi_{\mathrm{sub}}(x,x') &:\equiv \exists w\,\exists d\,\exists e\,\bigl(U_R(w)\wedge U_D(d)\wedge U_E(e) \\
  &\qquad\qquad\qquad \wedge E(x',d)\wedge E(w,d)\wedge E(x,e)\wedge E(w,e)\bigr).
\end{align*}
If $\cC\neq\emptyset$, setting $U_L=\emptyset$ shows $\emptyset\in\cT_{\mathrm{sub}}(\cC)$, so monadic dependence yields a simple graph $F_0^*\notin\cT_{\mathrm{sub}}(\cC)$ with $m_2:=|V(F_0^*)|\ge 1$ (take $F_0^*:=K_1$ if $\cC=\emptyset$). Put
\begin{align*}
  m &:= \max(m_2,L_\theta,M_{\mathrm{neq}}), & k_0(\cC) &:= 2m, & N_2 &:= R_{\mathrm{bip}}(m;2^{2K+2},2), \\
  R_1 &:= S_{\mathrm{fib}}(N_2), & C_1 &:= (N_2-1)\binom{R_1}{N_2}+1, & C_0 &:= S_{\mathrm{fib}}(C_1),
\end{align*}
and $M_0(\cC):=\max\bigl(3,\,C_0,\,(R_1-1)\binom{C_0}{C_1}+1\bigr)$. Suppose for contradiction that some $G\in\cC$ and partition $(\mathrm{Const},\Xi,\mathrm{Zeta})$ produce $M_0^2$ pairwise distinct sets $X_{u,v}\in\cS^{(k_0)}(G)$.

*Two-pass matching and homogenization.* Applying Corollary~(cor:matching) ($k_0\ge M_{\mathrm{neq}}$) to $(X_{u,v})_{v\in[C_0]}$ on each row $u\in[M_0]$ and pigeonholing over $\binom{C_0}{C_1}$ column subsets yields an $R_1\times C_1$ subgrid with vertices $y_{u,v}$ satisfying $y_{u,v}\in X_{u,v'}\iff v=v'$. Applying Corollary~(cor:matching) to each surviving column and pigeonholing over $\binom{R_1}{N_2}$ row subsets yields an $N_2\times N_2$ subgrid also carrying vertices $z_{u,v}$ with $z_{u,v}\in X_{u',v}\iff u=u'$. Coloring $((u_1,u_2),(v_1,v_2))\in[N_2]^2\times[N_2]^2$ by $\ind[y_{u_1,v_1}\in X_{u_2,v_2}]$, $\ind[z_{u_1,v_1}\in X_{u_2,v_2}]$, and the at most $2K$ edge bits between $(\bar{\xi}_{u_2},\bar{\zeta}_{v_2})$ and $(y_{u_1,v_1},z_{u_1,v_1})$ ($\le 2^{2K+2}$ colors), Lemma~(lem:bip-ramsey) ($\ell=2$) extracts a homogeneous $[m]^2$ subgrid.

*Truth-table collapse.* Write $T(\sigma,\tau):=\ind[y_{u,v}\in X_{u',v'}]$ for $(\sigma,\tau)=(\otp(u,u'),\otp(v,v'))\in\{<,=,>\}^2$; we already have $T(=,=)=1$ and $T(=,<)=T(=,>)=0$. For each $\tau\in\{<,=,>\}$, fixing $(v,v')$ of type $\tau$ and varying $u,u'\in[m]$ forces $T(<,\tau)=T(>,\tau)=:\gamma_\tau$ by Lemma~(lem:theta-props)(1) ($m\ge L_\theta$). When $\tau\neq{=}$, $T(=,\tau)=0$ and $\gamma_\tau=1$ would give $y_{u,v}\in X_{u',v'}\iff u\neq u'$, contradicting Lemma~(lem:tuple-bounds)(2) via $\Real_{k_0}(X_{u',v'})$ ($k_0,m\ge M_{\mathrm{neq}}$); hence $\gamma_<=\gamma_>=0$. Thus either *Y-point* ($\gamma_= =0$, i.e., $y_{u,v}\in X_{u',v'}\iff (u,v)=(u',v')$) or *Y-col* ($\gamma_= =1$, i.e., $y_{u,v}\in X_{u',v'}\iff v=v'$) holds, and symmetrically *Z-point* or *Z-row* ($z_{u,v}\in X_{u',v'}\iff u=u'$).

*Transducing $F_0^*$.* If Y-point holds (and symmetrically if Z-point holds), then since $m\ge L_\theta\ge 4$, $y_{1,1}\in X_{1,1}\setminus X_{2,1}$ and monotonicity of $\theta$ give $\gamma^*\in\Xi$ with $E_G(\xi_{1,\gamma^*},y_{1,1})\wedge\neg E_G(\xi_{2,\gamma^*},y_{1,1})$; homogeneity and Lemma~(lem:tuple-bounds)(1) ($m\ge L_\theta>L$, ruling out $u'\le u$) force $x_u:=\xi_{u,\gamma^*}$ to satisfy $E_G(x_{u'},y_{u,v})\iff u'=u$ on $[m]^2$. Symmetrically, $y_{1,1}\in X_{1,1}\setminus X_{1,2}$ supplies $\delta^*\in\mathrm{Zeta}$ and $w_v:=\zeta_{v,\delta^*}$ with $E_G(w_{v'},y_{u,v})\iff v'=v$. If instead both Y-col and Z-row hold, set $x_u:=z_{u,1}$ and $w_v:=y_{1,v}$ ($u,v\in[m_2]$), so $x_{u'}\in X_{u,v}\iff u'=u$ and $w_{v'}\in X_{u,v}\iff v'=v$; since $|\{x_1,\dots,x_{m_2},w_1,\dots,w_{m_2}\}|\le 2m_2\le k_0$, $\Real_{k_0}(X_{u,v})$ yields $y'_{u,v}\in V(G)$ (re-denoted $y_{u,v}$) with $E_G(x_{u'},y_{u,v})\iff u'=u$ and $E_G(w_{v'},y_{u,v})\iff v'=v$ on $[m_2]^2$.

In both cases $x_1,\dots,x_{m_2}$ are pairwise distinct (separated by $y_{u,u}$). Color $G$ by $U_L:=\{x_u:u\in[m_2]\}$, $U_R:=\{w_v:v\in[m_2]\}$, $U_D:=\{y_{a,a}:a\in[m_2]\}$, and $U_E:=\{y_{b,c}:\{b,c\}\in E(F_0^*)\}$ (overlaps permitted). Any witness $(w_v,y_{a,a},y_{b,c})\in U_R\times U_D\times U_E$ for $\psi_{\mathrm{sub}}(x_u,x_{u'})$ forces $a=u'=v$, $b=u$, and $c=v=u'$, so $\{u,u'\}=\{b,c\}\in E(F_0^*)$; conversely $(w_{u'},y_{u',u'},y_{u,u'})$ witnesses every $\{u,u'\}\in E(F_0^*)$. Hence $F_0^*\in\cT_{\mathrm{sub}}(G)$, contradiction.

**Definition (4-Sort Simple Host Graph $H_{\mathrm{simp}}(G)$).** 
For an $(H_{t_0},\overline{M}_{t_0},K_{c_0}^{\mathrm{irrefl}})$-free monadically dependent class $\cC$, fix $k_0(\cC),M_0(\cC)$ from Lemma~(lem:no-coding), set $k^*:=\max\bigl(k_0(\cC),\,Q_0+L-1,\,N_0+1\bigr)$, $T:=(k^*)^{M_{\max}+1}$, and $\cS(G):=\cS^{(k^*)}(G)$. For every $G\in\cC$, define the irreflexive (simple) graph $H_{\mathrm{simp}}(G)$ on the disjoint union of four vertex sorts
\[
  P_0 := \{(\mathrm{vtx},v):v\in V(G)\}, \qquad
  P_{\mathrm{loop}} := \{(\mathrm{loop},u):(u,u)\in E_{\mathrm{res}}(G)\},
\]
\[
  P_S := \{(\mathrm{set},X):X\in\cS(G)\}, \qquad
  P_{\mathrm{top}} := \{(\mathrm{top},X):X\in\cS(G)\},
\]
whose undirected edges are exclusively:

  
- [\textup{(E1)}] $\{(\mathrm{vtx},u),(\mathrm{vtx},w)\}$ for $\{u,w\}\in E_{\mathrm{res}}^{\mathrm{offdiag}}(G)$;
  
- [\textup{(E2)}] $\{(\mathrm{vtx},u),(\mathrm{loop},u)\}$ for $(u,u)\in E_{\mathrm{res}}(G)$;
  
- [\textup{(E3)}] $\{(\mathrm{vtx},u),(\mathrm{top},X)\}$ for $(u,X)\in J_{\max}(G)$;
  
- [\textup{(E4)}] $\{(\mathrm{top},X),(\mathrm{set},X)\}$ for $X\in\cS(G)$;
  
- [\textup{(E5)}] $\{(\mathrm{vtx},w),(\mathrm{set},X)\}$ for $(w,X)\in I_{\min}(G)$; and
  
- [\textup{(E6)}] $\{(\mathrm{set},Y),(\mathrm{set},X)\}$ for $(Y,X)\in H_{\mathrm{cov}}(G)$.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[
  >=Stealth,
  sortbox/.style={draw, rounded corners=3pt, minimum width=2.45cm, minimum height=0.95cm, align=center, font=\small},
  edgelab/.style={font=\scriptsize, inner sep=1.5pt, fill=white}
]
  \node[sortbox, fill=gray!8] (p0) at (0,0) {$P_0$\\[-1pt]{\scriptsize $(\mathrm{vtx},v)$}};
  \node[sortbox, fill=gray!8] (ploop) at (-4.8,0) {$P_{\mathrm{loop}}$\\[-1pt]{\scriptsize $(\mathrm{loop},u)$}};
  \node[sortbox, fill=gray!8] (ptop) at (4.3,1.2) {$P_{\mathrm{top}}$\\[-1pt]{\scriptsize $(\mathrm{top},X)$}};
  \node[sortbox, fill=gray!8] (ps) at (4.3,-1.2) {$P_S$\\[-1pt]{\scriptsize $(\mathrm{set},X)$, height $C_1,\dots,C_d$}};

  \draw[thick] (p0.west) -- node[edgelab, above=3pt] {(E2) $(u,u)\in E_{\mathrm{res}}$} (ploop.east);
  \draw[thick] ([xshift=-12pt]p0.north) .. controls (-0.9,1.35) and (0.9,1.35) .. ([xshift=12pt]p0.north)
    node[edgelab, midway, above=2pt] {(E1) $E_{\mathrm{res}}^{\mathrm{offdiag}}$ ($2T{-}1$ colors)};
  \draw[thick] (p0.east) -- node[edgelab, sloped, above=2pt] {(E3) $J_{\max}$} (ptop.west);
  \draw[thick] (ptop) -- node[edgelab, right=3pt] {(E4) $X=X$} (ps);
  \draw[thick] (p0.south east) -- node[edgelab, sloped, below=2pt] {(E5) $I_{\min}$} (ps.west);
  \draw[thick, ->] ([yshift=6pt]ps.east) .. controls (7.1,-0.5) and (7.1,-1.9) .. ([yshift=-6pt]ps.east)
    node[edgelab, midway, right=2pt] {(E6) $H_{\mathrm{cov}}$ ($E_\downarrow$)};
\end{tikzpicture}
\caption{The $4$-sort host graph $H_{\mathrm{simp}}(G)$ of Definition~(def:host): residual edges stay inside $P_0$ and $P_{\mathrm{loop}}$, while non-residual edges $E_G(u,w)$ are recovered via $u \xrightarrow{\mathrm{(E3)}} (\mathrm{top},X_1) \xrightarrow{\mathrm{(E4)}} (\mathrm{set},X_1) \xrightarrow{E_\downarrow^*} (\mathrm{set},X_m) \xrightarrow{\mathrm{(E5)}} w$ along strictly descending height classes $C_1,\dots,C_d$.}
\end{figure}

We now prove directly that $\cH_{\mathrm{simp}}:=\{H_{\mathrm{simp}}(G):G\in\cC\}$ is nowhere dense: if arbitrarily large shallow clique minors existed in $\cH_{\mathrm{simp}}$, they would produce a fixed-profile grid of cross-disjoint short paths whose $2K$-homogeneous pullback FO-transduces every finite simple graph via an $(L_{\mathrm{sub}}-1)$-subdivision.

**Theorem (Direct Nowhere-Denseness of $\cH_{\mathrm{simp}}$).** 
For every $(H_{t_0},\overline{M}_{t_0},K_{c_0}^{\mathrm{irrefl}})$-free monadically dependent class $\cC$, the class $\cH_{\mathrm{simp}}:=\{H_{\mathrm{simp}}(G):G\in\cC\}$ is nowhere dense.

**Proof.** 
We first establish uniform $K_{R,R}$-freeness for $R:=R_{\mathrm{bip}}(T;8,1)$ (noting $T=(k^*)^{M_{\max}+1}\ge 7^2\ge 2$). Given disjoint $U,V\subseteq V(H_{\mathrm{simp}}(G))$ forming a $K_{R,R}$ subgraph, color each $(u,v)\in U\times V$ by one of $8$ blocks: the two directions of~(E1) ($(a,b)\in E_{\mathrm{res}}$ or $(b,a)\in E_{\mathrm{res}}$), the two directions of~(E6) ($(Y,X)\in H_{\mathrm{cov}}$ or $(X,Y)\in H_{\mathrm{cov}}$), and the four cross-sort blocks~(E2)--(E5). Lemma~(lem:bip-ramsey) ($\ell=1,c=8$) extracts a monochromatic $K_{T,T}$; since $K_{T,T}$ is connected, each cross-sort block places one side in each sort. By Corollary~(cor:bicliques) (and maximum degree $1$ on~(E2) and~(E4)), every block is $K_{T,T}$-free, contradiction. Thus $\cH_{\mathrm{simp}}$ is $K_{R,R}$-free.

Suppose now that $\cH_{\mathrm{simp}}$ is not nowhere dense: for some $r\ge 0$ and every $M'\ge 2$, some $H=H_{\mathrm{simp}}(G)$ ($G\in\cC$) contains $K_{2M'}$ as a depth-$r$ minor with pairwise disjoint branch sets $A_1,\dots,A_{M'},B_1,\dots,B_{M'}$ of radius $\le r$ around centers $a_i\in A_i$ and $b_j\in B_j$. If $a_i\in P_{\mathrm{loop}}$, then $|A_i|\ge 2$ (as $A_i$ touches $B_1$ and $B_2$), so replacing $a_i$ by its unique neighbor in $A_i\cap P_0$ preserves radius $\le r$; similarly we may take $b_j\notin P_{\mathrm{loop}}$. Concatenating a shortest path in $H[A_i]$ from $a_i$ to an $A_i$--$B_j$ edge, that edge, and a shortest path in $H[B_j]$ to $b_j$ yields a simple path $P_{ij}=(w_{ij}^0,\dots,w_{ij}^{\ell_{ij}})\subseteq A_i\cup B_j$ ($1\le\ell_{ij}\le 2r+1$) whose internal vertices have degree $\ge 2$ (hence avoid $P_{\mathrm{loop}}$) and satisfy the cross-disjointness property
\begin{equation}
  i\neq i' \wedge j\neq j' \implies (A_i\cup B_j)\cap(A_{i'}\cup B_{j'})=\emptyset \implies \forall p,q\in[0,\ell_{ij}],\; w_{ij}^p\neq w_{i'j'}^q.
\end{equation}
Applying Lemma~(lem:bip-ramsey) ($\ell=1$) to $(\ell_{ij},\sort(w_{ij}^0),\dots,\sort(w_{ij}^{\ell_{ij}}))$ and pigeonholing over all finitely many profiles fixes $\ell\in[2,2r+1]$ (as $\ell=1$ violates $K_{R,R}$-freeness) and $(s_0,\dots,s_\ell)\in\{P_0,P_S,P_{\mathrm{top}}\}^{\ell+1}$ realized at every size $N\in\N$. Set $k_p:=1$ if $s_p=P_0$ ($\Rep_{P_0}:=V(G)$) and $k_p:=K$ otherwise ($\Rep_{s_p}:=\{\bar{c}\in V(G)^K:G\models\sigma_{k^*}(\bar{c})\}$), writing $[\bar{c}]_{s_p}\in V(H)$ for the represented $H$-vertex. Both
\[
  \Eq_{s_p}(\bar{c},\bar{c}') :\equiv \Rep_{s_p}(\bar{c})\wedge\Rep_{s_p}(\bar{c}')\wedge[\bar{c}]_{s_p}=[\bar{c}']_{s_p}
\]
and
\[
  \Adj_{s_p,s_{p+1}}(\bar{c},\bar{c}') :\equiv \Rep_{s_p}(\bar{c})\wedge\Rep_{s_{p+1}}(\bar{c}')\wedge\{[\bar{c}]_{s_p},[\bar{c}']_{s_{p+1}}\}\in E(H)
\]
are $\emptyset$-FO-definable over $G$. Choose representatives $\bar{w}_{ij}^p\in\Rep_{s_p}$ of $w_{ij}^p$, with $\bar{w}_{ij}^0:=\bar{a}_i$ independent of $j$ and $\bar{w}_{ij}^\ell:=\bar{b}_j$ independent of $i$.

*Subdivision and $2K$-homogenization.* Set $k_{\mathrm{mid}}:=\lfloor\ell/2\rfloor\ge 1$, $D:=2k_{\mathrm{mid}}-1$, and $L_{\mathrm{sub}}:=2k_{\mathrm{mid}}+2=D+3$. Given an arbitrary finite simple graph $F_0$, put $F_0^+:=F_0\sqcup\overline{K_2}$ ($|V(F_0^+)|\ge 2$, $E(F_0^+)=E(F_0)$), orient each $e\in E(F_0)$ as $a_e\to b_e$, and form the $(L_{\mathrm{sub}}-1)$-subdivision $F$ replacing $e$ by the path $a_e=x_{e,0}-x_{e,1}-\dots-x_{e,L_{\mathrm{sub}}}=b_e$. Partition $V(F)$ into $C_0:=V(F_0^+)$ and $C_k:=\{x_{e,k}:e\in E(F_0)\}$ ($1\le k\le L_{\mathrm{sub}}-1$), with bipartition $V_L:=\bigsqcup_{m=0}^{k_{\mathrm{mid}}} C_{2m}$ and $V_R:=\bigsqcup_{m=0}^{k_{\mathrm{mid}}} C_{2m+1}$. Put $m_F:=\max(|V_L|,|V_R|)$, $N_{\mathrm{hom}}:=\max(m_F,2R,2M_0,L_\theta,M_{\mathrm{neq}})+2K$, $N_1:=R_{\mathrm{bip}}(N_{\mathrm{hom}};2^{2\ell+2},2K)$, and $N:=S_{\mathrm{fib}}(N_1)$, and realize $(s_0,\dots,s_\ell)$ at size $N$ in some $G\in\cC$. If $k_0=1$, put $x_i:=(\bar{a}_i)_1\in V(G)$ on $[N_1]$; if $k_0=K$, Corollary~(cor:matching) ($k^*\ge N_0\ge M_{\mathrm{neq}}$, with $\theta(G;\bar{a}_1),\dots,\theta(G;\bar{a}_N)$ distinct as $a_1,\dots,a_N\in s_0$ lie in disjoint branch sets) extracts $N_1$ rows (re-indexed as $[N_1]$) and distinct $x_1,\dots,x_{N_1}\in V(G)$ with $x_{i'}\in\theta(G;\bar{a}_i)\iff i'=i$. For $\bar{i},\bar{j}\in[N_1]^K$, write $\bar{w}^p[\bar{i},\bar{j}]:=((\bar{w}_{i_c,j_c}^p)_c)_{c=1}^{k_p}$. Applying Lemma~(lem:bip-ramsey) on $[N_1]^{2K}\times[N_1]^{2K}$ to the at most $2\ell+2$ bits $\Eq_{s_p}(\bar{w}^p[\bar{i},\bar{j}],\bar{w}^p[\bar{i}',\bar{j}'])$ ($0\le p\le\ell$), $\Adj_{s_p,s_{p+1}}(\bar{w}^p[\bar{i},\bar{j}],\bar{w}^{p+1}[\bar{i}',\bar{j}'])$ ($0\le p<\ell$), and (when $k_0=K$) $x_{i_1}\in\theta(G;\bar{w}^0[\bar{i}',\bar{j}'])$ yields a homogeneous subgrid $[N_{\mathrm{hom}}]^2$ satisfying joint-order-type invariance~\textup{(Hom)}.

*Activity, Slide, and reserves.* A pattern $\tau$ at level $p$ is the order type of $(\bar{i},\bar{j})$ ($p_\tau\le k_p$ distinct rows $\bar{i}^*$, $q_\tau\le k_p$ distinct columns $\bar{j}^*$). A row slot $a\in[p_\tau]$ is *active* if varying $i^*_a$ strictly between $i^*_{a-1}$ and $i^*_{a+1}$ changes $[\cdot]_{s_p}$ (well-defined by~\textup{(Hom)}; column activity is analogous, and since $\bar{w}_{ij}^0=\bar{a}_i$ and $\bar{w}_{ij}^\ell=\bar{b}_j$, level~$0$ has no active column slots and level~$\ell$ has no active row slots). By *Slide*, moving inactive slots one by one bottom-up to $1,2,\dots$ and top-down to $N_{\mathrm{hom}},N_{\mathrm{hom}}-1,\dots$ stays inside each slot's open interval and preserves the concrete vertex $[\cdot]_{s_p}\in V(H)$, landing all rows in $[1,K]$ if no row slot is active, or all inactive rows in $[1,K]\cup[N_{\mathrm{hom}}-K+1,N_{\mathrm{hom}}]$ around a single active row $\alpha\in M_{\mathrm{mid}}:=[K+1,N_{\mathrm{hom}}-K]$ (and identically on columns). Embed $\iota_L:V_L\hookrightarrow M_{\mathrm{mid}}$ and $\iota_R:V_R\hookrightarrow M_{\mathrm{mid}}$ injectively. Define reserves $R_{p,c}:=\{(\bar{w}_{ij}^p)_c:i,j\in[K]\}$ and
\[
  \NonConst_p(\bar{c}) :\equiv \neg\exists\bar{d}\in\prod_{c=1}^{k_p} R_{p,c}\,\Eq_{s_p}(\bar{c},\bar{d})
\]
(noting that $\Rep_{s_p}(\bar{c})$ and $\bar{c}\sim_\theta\bar{d}$ automatically imply $\Rep_{s_p}(\bar{d})$). Every genuine node $\bar{w}_{i,j}^p$ ($i,j\in M_{\mathrm{mid}}$) satisfies $\NonConst_p$: if $\Eq_{s_p}(\bar{w}_{i,j}^p,\bar{d})$ held for $\bar{d}$ supported on $[1,K]$, then~\textup{(Hom)} would give $w_{K+1,K+1}^p=[\bar{d}]_{s_p}=w_{K+2,K+2}^p$, contradicting~(eq:cross-disj). For any valid tuple $\bar{c}$ with a grid representation, its active set $S(\bar{c}):=\iota_L^{-1}(\text{active rows})\cup\iota_R^{-1}(\text{active cols})$ is nonempty whenever $\NonConst_p(\bar{c})$ holds (by Slide).

*Coloring and structural claims.* Color $G$ with $U_X:=\{x_{\iota_L(u)}:u\in C_0\}$, $U_{\mathrm{out}}:=\{x_{\iota_L(u)}:u\in V(F_0)\}$, $A_{2m,c}:=\{(\bar{w}_{\iota_L(z),K+1}^0)_c:z\in C_{2m}\}$, $B_{2m+1,c}:=\{(\bar{w}_{K+1,\iota_R(z)}^\ell)_c:z\in C_{2m+1}\}$, $W_{p,c}:=\{(\bar{w}_{\iota_L(u),\iota_R(v)}^p)_c:(u,v)\in(V_L\times V_R)\cap E(F)\}$ ($1\le p<\ell$), and $R_{p,c}$. Three properties govern tuples drawn from these color buckets:

\smallskip
\noindent\textup{(TS) Two-Slot:} *In any valid pattern with $k_p=K$, if two distinct slots $s\neq s'$ (row or column) are active, some coordinate $c\in[K]$ carries both.* Otherwise, partitioning $[K]$ into coordinates on $s$ ($\Xi$), coordinates on $s'$ ($\mathrm{Zeta}$), and the rest ($\mathrm{Const}$) and varying $s,s'$ over $M_0$-blocks ($2M_0+K-2\le N_{\mathrm{hom}}$) yields $M_0^2$ sets $X(u,v)\in\cS^{(k^*)}(G)\subseteq\cS^{(k_0)}(G)$ that are pairwise distinct (using $M_0\ge 3$: a $(<,<)$-equality would give $X(2,1')=X(3,3')=X(2,2')$, and a $(<,>)$-equality would give $X(2,3')=X(3,1')=X(2,2')$, contradicting activity of $s'$), violating Lemma~(lem:no-coding). Consequently, every valid non-constant tuple has at most one active row and at most one active column: for $\bar{c}^p\in\prod_c W_{p,c}$, $S(\bar{c}^p)$ is a vertex or an edge of $F$ ($\diam_F(S(\bar{c}^p))\le 1$, also direct for $k_p=1$); for $\bar{y}\in\prod_c A_{2m,c}$ (resp.\ $\prod_c B_{2m+1,c}$), $S(\bar{y})=\{z\}$ with $z\in C_{2m}$ (resp.\ $C_{2m+1}$).

\smallskip
\noindent\textup{(IC) Index-Conservation:} *If $\Adj_{s_p,s_{p+1*}(\bar{c}^p,\bar{c}^{p+1})$ holds for valid non-constant tuples, then $S(\bar{c}^p)\cap S(\bar{c}^{p+1})\neq\emptyset$.} Otherwise pick $z\in S(\bar{c}^p)$ and $z'\in S(\bar{c}^{p+1})$, and Slide both tuples independently (preserving $[\cdot]_{s_p},[\cdot]_{s_{p+1}}$ and hence $\Adj$). On each axis, at most two distinct values remain in $M_{\mathrm{mid}}$ ($|M_{\mathrm{mid}}|\ge 2R$); re-placing them inside $M_{\mathrm{mid}}$ while preserving relative order so $z$ and $z'$ vary over $R$-blocks (holding any other active value fixed, using at most $2R$ slots) preserves joint order types and produces $R+R$ distinct vertices (disjoint across sides as $H$ is simple) forming $K_{R,R}$ in $H$, contradicting $K_{R,R}$-freeness.

\smallskip
\noindent\textup{(BL) Binding:} Put $\BindL(x,\bar{y}):\equiv U_X(x)\wedge(y_1=x)$ if $k_0=1$, and $U_X(x)\wedge\theta(x;\bar{y})\wedge\forall x'\in U_X\,(\theta(x';\bar{y})\to x'=x)$ if $k_0=K$. *For valid non-constant $\bar{y*\in\prod_c A_{0,c}$ with $S(\bar{y})=\{u^*\}$, $\BindL(x_{\iota_L(u)},\bar{y})$ forces $u^*=u$.} For $k_0=1$ this is immediate from distinctness of $a_i$. For $k_0=K$, Slide $\bar{y}$ around $\alpha:=\iota_L(u^*)\in M_{\mathrm{mid}}$ to $\tilde{y}(\alpha)$; varying $i,\alpha'\in M_{\mathrm{mid}}$ ($|M_{\mathrm{mid}}|\ge\max(L_\theta,M_{\mathrm{neq}})$), $\ind[x_i\in\theta(G;\tilde{y}(\alpha'))]$ depends only on $\otp(i,\alpha')\in\{<,=,>\}$, taking bits $(c_<,c_=,c_>)$ with $c_<=c_>$ by Lemma~(lem:theta-props)(1) and $(c_<,c_=,c_>)\neq(1,0,1)$ by Lemma~(lem:tuple-bounds)(2) ($k^*\ge M_{\mathrm{neq}}$). At $\alpha'=\alpha$, $\BindL$ rules out $(0,0,0)$ ($\theta$ holds at $x$) and $(1,1,1)$ ($|U_X|=|V(F_0^+)|\ge 2$ breaks uniqueness), leaving $(0,1,0)$ and hence $u^*=u$.

*Exact FO recovery of $F_0$.* Define
\begin{align*}
  \Psi_{\mathrm{step}}(\bar{c}^0,\bar{c}^\ell) &:\equiv \exists\bar{c}^1\dots\exists\bar{c}^{\ell-1}\,\biggl(\bigwedge_{p=1}^{\ell-1}\Bigl(\bigwedge_{c=1}^{k_p}W_{p,c}(c^p_c)\wedge\NonConst_p(\bar{c}^p)\Bigr) \\
  &\qquad\qquad\qquad\qquad \wedge \bigwedge_{p=0}^{\ell-1}\Adj_{s_p,s_{p+1}}(\bar{c}^p,\bar{c}^{p+1})\biggr).
\end{align*}
Whenever $\Psi_{\mathrm{step}}(\bar{c}^0,\bar{c}^\ell)$ holds between $S(\bar{c}^0)=\{z_L\}\subseteq V_L$ and $S(\bar{c}^\ell)=\{z_R\}\subseteq V_R$, picking $v_p\in S(\bar{c}^p)\cap S(\bar{c}^{p+1})$ ($0\le p<\ell$, so $v_0=z_L$ and $v_{\ell-1}=z_R$) via~\textup{(IC)} gives $\dist_F(z_L,z_R)\le\sum_{p=1}^{\ell-1}\dist_F(v_{p-1},v_p)\le\ell-1$ by~\textup{(TS)}; because $F$ is bipartite on $(V_L,V_R)$, $\dist_F(z_L,z_R)$ is odd and $\le\ell-1$, hence $\dist_F(z_L,z_R)\le D$. Now set $\nu_{\mathrm{tr}}(x):\equiv U_{\mathrm{out}}(x)$, $A_{L_{\mathrm{sub}},c}:=A_{0,c}$, and $\eta_{\mathrm{tr}}(x,y):\equiv\eta_{\mathrm{dir}}(x,y)\vee\eta_{\mathrm{dir}}(y,x)$, where
\begin{align*}
  \eta_{\mathrm{dir}}(x,y) \;:\equiv\; \exists\bar{y}_0\dots\exists\bar{y}_{L_{\mathrm{sub}}}\,\Biggl(&\BindL(x,\bar{y}_0)\wedge\BindL(y,\bar{y}_{L_{\mathrm{sub}}}) \\
  &\wedge \bigwedge_{m=0}^{k_{\mathrm{mid}}+1}\Bigl(\bigwedge_{c=1}^{k_0}A_{2m,c}(y_{2m,c})\wedge\NonConst_0(\bar{y}_{2m})\Bigr) \\
  &\wedge \bigwedge_{m=0}^{k_{\mathrm{mid}}}\Bigl(\bigwedge_{c=1}^{k_\ell}B_{2m+1,c}(y_{2m+1,c})\wedge\NonConst_\ell(\bar{y}_{2m+1}) \\
  &\qquad\qquad \wedge \Psi_{\mathrm{step}}(\bar{y}_{2m},\bar{y}_{2m+1})\wedge\Psi_{\mathrm{step}}(\bar{y}_{2m+2},\bar{y}_{2m+1})\Bigr)\Biggr).
\end{align*}
Every oriented edge $e=(u\to v)\in E(F_0)$ satisfies $\eta_{\mathrm{dir}}(x_{\iota_L(u)},x_{\iota_L(v)})$ via the genuine tuples along the subdivided path $(x_{e,0},\dots,x_{e,L_{\mathrm{sub}}})$. Conversely, any witness for $u,v\in V(F_0)$ yields active vertices $z_0=u$ (by~\textup{(BL)}), $z_k=x_{e_k,k}\in C_k$ for $1\le k\le L_{\mathrm{sub}}-1$, and $z_{L_{\mathrm{sub}}}=v$ with $\dist_F(z_k,z_{k+1})\le D=L_{\mathrm{sub}}-3$. Since $L_{\mathrm{sub}}-1>D$, we must have $a_{e_1}=u$ and $b_{e_{L_{\mathrm{sub}}-1}}=v$; for $1\le k\le L_{\mathrm{sub}}-2$ with $e_k\neq e_{k+1}$, opposite-end transitions cost at least $L_{\mathrm{sub}}-1>D$, leaving only a tail-switch ($a_{e_k}=a_{e_{k+1}}$, costing $2k+1\le D$, i.e., $k\le k_{\mathrm{mid}}-1$) or a head-switch ($b_{e_k}=b_{e_{k+1}}$, costing $2L_{\mathrm{sub}}-2k-1\le D$, i.e., $k\ge k_{\mathrm{mid}}+2$). Thus $a_{e_k}=u$ for $1\le k\le k_{\mathrm{mid}}+1$ and $b_{e_k}=v$ for $k_{\mathrm{mid}}+1\le k\le L_{\mathrm{sub}}-1$, forcing $e_{k_{\mathrm{mid}}+1}=(u\to v)\in E(F_0)$ and hence $u\neq v$. Since $(\nu_{\mathrm{tr}},\eta_{\mathrm{tr}})$ depends only on the profile $(\ell,s_0,\dots,s_\ell)$ and $(K,k^*)$---not on $F_0$---the class $\cC$ FO-transduces every finite simple graph, contradicting monadic dependence.

## Elementary MNEP Refutation and Proofs of Main Results

Before closing Theorem~(thm:main), we give a direct finite Ramsey refutation of MNEP on $\ep$-transductions of nowhere dense classes. Pulling back an $\ep$-MNEP formula reduces it to a finite disjunction of conjunctive homomorphism patterns, after which $4$-tuple Ramsey with top-padding either splices a diagonal contradiction or builds arbitrarily large shallow clique minors.

**Theorem (Elementary Refutation of MNEP on $\ep$-Transductions).** 
If $\cD$ is a nowhere dense class of finite partially reflexive graphs and $\cC\subseteq\sT(\cD)$ is an $\ep$-transduction of $\cD$, then no $\ep$-formula $\phi(\bar{x},\bar{y})$ over colored graphs has MNEP on $\cC$.

**Proof.** 
Write $\sT=(\nu,\eta)\circ\Gamma_\sigma$ with $\sigma$ disjoint from the colors $\tau$ of $\phi(\bar{x},\bar{y})$ ($|\bar{x}|=|\bar{y}|=t$). Substituting $\eta(u,v)$ for $E(u,v)$ in $\phi$ and relativizing each $\exists z\,\chi$ to $\exists z\,(\nu(z)\wedge\chi)$ yields an $\ep$-formula $\psi(\bar{x},\bar{y})$ over $(\sigma\cup\tau)$-colored graphs such that $\sI(H^+)^{+\tau}\models\phi(\bar{a},\bar{b})\iff H^{+\tau}\models\psi(\bar{a},\bar{b})$ for all $\bar{a},\bar{b}\in\nu(H^+)^t$. Putting $\psi$ in disjunctive normal form $\bigvee_{m=1}^M\exists\bar{z}_m\,\gamma_m(\bar{x},\bar{y},\bar{z}_m)$ and quotienting $\{\bar{x},\bar{y},\bar{z}_m\}$ by the equality atoms of each conjunction $\gamma_m$ yields finite colored pattern graphs $Q_m$ ($|V(Q_m)|\le s$) with tuples $\bar{x}^{(m)},\bar{y}^{(m)}\in V(Q_m)^t$ such that $H^{+\tau}\models\psi(\bar{a},\bar{b})$ iff some homomorphism $h:Q_m\to H^{+\tau}$ satisfies $(h(\bar{x}^{(m)}),h(\bar{y}^{(m)}))=(\bar{a},\bar{b})$.

Suppose for arbitrarily large $N$ there exist $H\in\cD$, a coloring $H^+$ (denoting $H^{+\tau}$), and $\bar{a}_1,\dots,\bar{a}_N\in V(H)^t$ with homomorphisms $h_{ij}:Q_{m(i,j)}\to H^+$ ($1\le i<j\le N$) and $H^+\not\models\psi(\bar{a}_i,\bar{a}_i)$ ($i\in[N]$). Color each $4$-subset $S=\{s_1<s_2<s_3<s_4\}\subseteq[N]$ by $(m(s_\alpha,s_\beta))_{1\le\alpha<\beta\le 4}$ together with all equalities among $\{h_{s_\alpha,s_\beta}(u):u\in V(Q_{m(s_\alpha,s_\beta)})\}$. By $4$-uniform Ramsey's theorem, extract a monochromatic $(n+2)$-subset (re-indexed as $[n+2]$) for arbitrarily large $n\ge 5$. For any $1\le i<j\le n$ and $1\le i'<j'\le n$, padding the $q\in\{2,3,4\}$ sorted elements of $\{i,j,i',j'\}$ at the top with $\{n+1,\dots,n+4-q\}$ forms a $4$-subset of $[n+2]$ in which $(i,j)$ and $(i',j')$ occupy fixed initial-segment positions determined solely by $\otp(i,j,i',j')$. Thus on $[n]$, $m(i,j)\equiv m^*$ is constant (put $Q:=Q_{m^*}$, $\bar{x}:=\bar{x}^{(m^*)}$, $\bar{y}:=\bar{y}^{(m^*)}$) and $\ind[h_{ij}(u)=h_{i'j'}(v)]$ depends solely on $(u,v,\otp(i,j,i',j'))$.

Set $A:=\{u\in V(Q):h_{12}(u)=h_{13}(u)=h_{23}(u)\}$, noting $h_{12}(x_p)=a_{1,p}=h_{13}(x_p)$ and $h_{13}(y_p)=a_{3,p}=h_{23}(y_p)$ for all $p\in[t]$. If no connected component of $Q\setminus A$ meets both $\{x_p\notin A\}$ and $\{y_q\notin A\}$, let $W$ be the union of components of $Q\setminus A$ meeting $\{x_p\notin A\}$, and define $h:=h_{23}$ on $A\cup W$ and $h:=h_{12}$ on $V(Q)\setminus(A\cup W)$. Since $h_{23}|_A=h_{12}|_A$ and no edge of $Q$ joins $W$ to $V(Q)\setminus(A\cup W)$, $h:Q\to H^+$ is a homomorphism with $h(\bar{x})=h(\bar{y})=\bar{a}_2$, contradicting $H^+\not\models\psi(\bar{a}_2,\bar{a}_2)$.

Otherwise, classify $u\in V(Q)\setminus A$ via $\SL(u):\iff h_{12}(u)=h_{13}(u)$ and $\SR(u):\iff h_{13}(u)=h_{23}(u)$ into $V_L:=\{\SL\wedge\neg\SR\}$ (containing $\{x_p\notin A\}$), $V_R:=\{\neg\SL\wedge\SR\}$ (containing $\{y_q\notin A\}$), and $V_P:=\{\neg\SL\wedge\neg\SR\}$, and take a shortest $V_L$--$V_R$ path $u_0-u_1-\dots-u_r$ ($1\le r\le s$) in $Q\setminus A$, so $u_1,\dots,u_{r-1}\in V_P$. On $[n]$ ($n\ge 5$), homogeneity yields two properties. First, $h_{ij}(u_0)=h_{in}(u_0)=:L(i)$ is injective on $[1,n-1]$ (by $\neg\SR(u_0)$ on $i<i'<n$), and $h_{ij}(u_r)=h_{1j}(u_r)=:R(j)$ is injective on $[2,n]$ (by $\neg\SL(u_r)$ on $1<j<j'$). Second, by *Twin-Duplication*, for any $u\in V_P$, $w\in V(Q)$, and $(i,j)\neq(i',j')$ ($i<j$, $i'<j'$), we have $h_{ij}(u)\neq h_{i'j'}(w)$: indeed, either $i\notin\{i',j'\}$ or $j\notin\{i',j'\}$, so inserting a twin $i^+$ ($i<i^+<j$) immediately above $i$ or $j^-$ ($i<j^-<j$) immediately below $j$ into the ($\le 4$)-element order $\{i,j,i',j'\}$ embeds into $[n]$ ($n\ge 5$) and forces $h_{\tilde{i}\tilde{j}}(u)=h_{\tilde{i}'\tilde{j}'}(w)=h_{\tilde{i}^+\tilde{j}}(u)$ (yielding $\SR(u)$) or $h_{\tilde{i}\tilde{j}^-}(u)=h_{\tilde{i}'\tilde{j}'}(w)=h_{\tilde{i}\tilde{j}}(u)$ (yielding $\SL(u)$), contradiction.

Split $[2,n-1]$ into $I_1:=\{2,\dots,m+1\}$ and $I_2:=\{m+2,\dots,2m+1\}$, where $m:=\lfloor(n-2)/2\rfloor$. We have $L(I_1)\cap R(I_2)=\emptyset$: if $L(i)=R(j)$ for some $1<i<j<n$, then $h_{ij}(u_0)=h_{ij}(u_r)$, so homogeneity on $2<3<4$ ($n\ge 5$) gives $R(3)=h_{23}(u_r)=h_{23}(u_0)=L(2)=h_{24}(u_0)=h_{24}(u_r)=R(4)$, contradicting injectivity of $R$. For each $(i,j)\in I_1\times I_2$, $L(i)\neq R(j)$ and Twin-Duplication ensures every $h_{ij}(u_q)$ ($1\le q<r$) is private to $(i,j)$ and outside $L(I_1)\cup R(I_2)$ (since $j<n$ and $i>1$ imply $(i,j)\neq(i',n)$ and $(i,j)\neq(1,j')$). Shortening $(h_{ij}(u_0),\dots,h_{ij}(u_r))$ therefore yields a simple path $P_{ij}$ of length in $[1,r]$ in $H^{\mathrm{simp}}$ with private interior $\operatorname{int}(P_{ij})$ disjoint from $L(I_1)\cup R(I_2)$. Given any $p\ge 1$, take $n\ge\max\bigl(5,\,2\max(p,\binom{p}{2})+2\bigr)$ (so $m\ge\max(p,\binom{p}{2})$), choose distinct $i_1,\dots,i_p\in I_1$ and distinct $(j_{\alpha,\beta})_{1\le\alpha<\beta\le p}$ in $I_2$, and set
\begin{align*}
  B_\alpha &:= \{L(i_\alpha)\} \;\cup\; \bigcup_{\beta\in[p]\setminus\{\alpha\}} \operatorname{int}\bigl(P_{i_\alpha,\,j_{\min(\alpha,\beta),\max(\alpha,\beta)}}\bigr) \\
  &\qquad \cup\; \{R(j_{\alpha,\beta}) : \alpha<\beta\le p\}
  \qquad (\alpha\in[p]).
\end{align*}
The sets $B_1,\dots,B_p$ are pairwise disjoint, each has radius $\le r\le s$ around $L(i_\alpha)$ in $H^{\mathrm{simp}}[B_\alpha]$, and for $\alpha<\beta$ the predecessor of $R(j_{\alpha,\beta})\in B_\alpha$ on $P_{i_\beta,j_{\alpha,\beta}}$ lies in $B_\beta$. Thus $K_p$ is a depth-$s$ minor of $H^{\mathrm{simp}}$ for every $p\ge 1$, contradicting nowhere denseness of $\cD$.

**Lemma (Quantifier-Free Color-Free MNEP Witnesses).** 
If a class $\cC$ of graphs fails to be irreflexive-clique-free or semi-ladder-free, then a quantifier-free positive $\{E\}$-formula has MNEP on $\cC$.

**Proof.** 
Direct check: $\phi_1(x,y):\equiv E(x,y)$ on $v_1,\dots,v_n$ in $K_n^{\mathrm{irrefl}}$; $\phi_2(x_1,x_2;y_1,y_2):\equiv E(x_1,y_2)$ on $(a_i,b_i)_{i=1}^n$ in semi-induced $\overline{M}_n$; and $\phi_3(x_1,x_2;y_1,y_2):\equiv E(x_1,y_2)\vee E(y_1,x_2)$ on $(a_{i+1},b_i)_{i=1}^n$ in semi-induced $H_{n+1}$.

**Proof (Proof of Theorem~(thm:main)).** 
Implications $(3)\Rightarrow(5)$ and $(4)\Rightarrow(5)$ are immediate, and $(5)\Rightarrow(2)$ is Theorem~(thm:mnep-refute).

For $(5)\Rightarrow(1)$, assume $\cC\subseteq\sT(\cD)$ with $\cD$ nowhere dense. Theorem~(thm:mnep-refute) and Lemma~(lem:mnep-witness) show $\cC$ is semi-ladder-free and irreflexive-clique-free. Moreover, $\cD$ is a $1$-color non-copying FO-transduction of the nowhere dense simple class $\cD^{\mathrm{simp}}$ (marking looped vertices $P$ via $E(x,y)\vee(x=y\wedge P(x))$), $\cD^{\mathrm{simp}}$ is monadically dependent~\cite{AA14}, and FO-transductions compose, so $\cC$ is monadically dependent.

For $(2)\Rightarrow(1)$, Lemma~(lem:mnep-witness) gives semi-ladder-freeness and irreflexive-clique-freeness. By~\cite[Corollary~7.3]{MS26}, any semi-ladder-free class that is not monadically dependent $\ep$-transduces all reflexive graphs (in particular all $\overline{M}_n^{\mathrm{refl}}$), pulling back $E(x_1,y_2)$ to an $\ep$-MNEP formula on $\cC$ as in the first step of Theorem~(thm:mnep-refute), contradicting~(2).

For $(1)\Rightarrow(3)$ and $(1)\Rightarrow(4)$ simultaneously, assume~(1) with parameters $t_0,c_0\ge 1$, and fix $d,k^*,T$ and the $4$-sort simple host $H_{\mathrm{simp}}(G)$ of Definition~(def:host). By Theorem~(thm:nowhere-dense), $\cH_{\mathrm{simp}}:=\{H_{\mathrm{simp}}(G):G\in\cC\}$ and $\cH_{\mathrm{simp}}^{\mathrm{refl}}:=\{(H_{\mathrm{simp}}(G))^{\mathrm{refl}}:G\in\cC\}$ are nowhere dense classes of irreflexive and reflexive graphs, respectively. For each $G\in\cC$, let $V(G)=\bigsqcup_{a=1}^{2T-1}V_a$ be a proper coloring of $(V(G),E_{\mathrm{res}}^{\mathrm{offdiag}}(G))$ (Corollary~(cor:bicliques)(3)), and for $X\in\cS(G)$ let $h(X)\in[d]$ be the maximum length of a strict inclusion chain in $\cS(G)$ ending at $X$ (Lemma~(lem:theta-props)(1), so $(Y,X)\in H_{\mathrm{cov}}(G)\implies h(Y)<h(X)$). Expand both $H_{\mathrm{simp}}(G)$ and $(H_{\mathrm{simp}}(G))^{\mathrm{refl}}$ by the pairwise disjoint unary partition
\[
  \Sigma := \{P_{0,1},\dots,P_{0,2T-1},\; P_{\mathrm{loop}},\; P_{\mathrm{top}},\; C_1,\dots,C_d\},
\]
setting $P_{0,a}:=\{(\mathrm{vtx},v):v\in V_a\}$ and $C_a:=\{(\mathrm{set},X):X\in\cS(G),\,h(X)=a\}$. Abbreviating $P_0(x):\equiv\bigvee_{a=1}^{2T-1}P_{0,a}(x)$, $P_S(x):\equiv\bigvee_{a=1}^d C_a(x)$, and $E_\downarrow(x,y):\equiv\bigvee_{1\le a<b\le d}\bigl(C_b(x)\wedge C_a(y)\wedge E_H(x,y)\bigr)$, define the fixed non-copying, symmetric, equality-free, negation-free $\ep$-interpretation $\bigl(\nu(x):\equiv P_0(x),\,\eta(u,w):\equiv\varphi_{\mathrm{rec}}^+(u,w)\vee\varphi_{\mathrm{rec}}^+(w,u)\bigr)$, where $\varphi_{\mathrm{rec}}^+(u,w)$ is the disjunction of:
\begin{align*}
  \varphi_{0a}(u,w) &:\equiv \bigvee_{1\le a\neq b\le 2T-1}\bigl(P_{0,a}(u)\wedge P_{0,b}(w)\wedge E_H(u,w)\bigr), \\
  \varphi_{0b}(u,w) &:\equiv \exists z\,\bigl(P_0(u)\wedge P_{\mathrm{loop}}(z)\wedge P_0(w)\wedge E_H(u,z)\wedge E_H(z,w)\bigr), \\
  \varphi_m(u,w) &:\equiv \exists x_{\mathrm{top}}\,\exists x_1\dots\exists x_m\,\Bigl(P_0(u)\wedge P_{\mathrm{top}}(x_{\mathrm{top}})\wedge P_S(x_1)\wedge P_S(x_m)\wedge P_0(w) \\
  &\qquad \wedge E_H(u,x_{\mathrm{top}})\wedge E_H(x_{\mathrm{top}},x_1)\wedge\bigwedge_{k=1}^{m-1}E_\downarrow(x_k,x_{k+1})\wedge E_H(x_m,w)\Bigr)
\end{align*}
for $1\le m\le d$. Every $E_H$-atom in $\varphi_{\mathrm{rec}}^+$ is guarded by disjoint predicates of $\Sigma$, so self-loops never fire and $\eta$ evaluates identically on $H_{\mathrm{simp}}(G)^+$ and $((H_{\mathrm{simp}}(G))^{\mathrm{refl}})^+$.

*Soundness.* Disjunct $\varphi_{0a}$ yields $\{u,w\}\in E_{\mathrm{res}}^{\mathrm{offdiag}}(G)\subseteq E_G$; disjunct $\varphi_{0b}$ forces $u=v=w$ with $(v,v)\in E_{\mathrm{res}}(G)\subseteq E_G$ (since $(\mathrm{loop},v)\in P_{\mathrm{loop}}$ has unique non-self neighbor $(\mathrm{vtx},v)$); and disjunct $\varphi_m$ yields $x_{\mathrm{top}}=(\mathrm{top},X_1)$ ($X_1\subseteq N_G(u)$), $x_1=(\mathrm{set},X_1)$, $H_{\mathrm{cov}}$-comparable pairs $(X_k,X_{k+1})$ with $h(X_k)>h(X_{k+1})$ (forcing $X_{k+1}\subsetneq X_k$), and $w\in X_m$, hence $w\in X_m\subsetneq\dots\subsetneq X_1\subseteq N_G(u)$, so $E_G(u,w)$ holds.

*Completeness.* Given $E_G(u,w)$, if $(u,w)\in E_{\mathrm{res}}(G)$ then properness of $\{V_a\}$ (when $u\neq w$) or $z=(\mathrm{loop},u)$ (when $u=w$) fires $\varphi_{0a}$ or $\varphi_{0b}$. Otherwise, picking an inclusion-maximal $X_1\in\{X\in\cS(G):w\in X\subseteq N_G(u)\}$ gives $(u,X_1)\in J_{\max}(G)$, and repeatedly picking an inclusion-maximal $X_{k+1}\in\{Y\in\cS(G):w\in Y\subsetneq X_k\}$ gives $(X_{k+1},X_k)\in H_{\mathrm{cov}}(G)$ with $h(X_{k+1})<h(X_k)$, terminating at $(w,X_m)\in I_{\min}(G)$ for some $m\in[d]$ and firing $\varphi_m$.

**Proof (Proof of Corollaries~(cor:ep-conj)--(cor:cf-sc)).** 
Reflexive classes exclude $K_1^{\mathrm{irrefl}}$ ($c_0=1$), so Theorem~(thm:main) $(1)\Leftrightarrow(3)\Leftrightarrow(4)\Leftrightarrow(5)$ gives Corollary~(cor:ep-conj), and $(5)\Rightarrow(1)$ gives Corollary~(cor:preservation). For Corollary~(cor:cf-sc), any co-matching-free monadically stable simple class $\cC_{\mathrm{simp}}$ is half-graph-free (otherwise coloring the two sides $U_A,U_B$ with $\nu:=U_A\vee U_B$ and $\eta(x,y)\equiv((U_A(x)\wedge U_B(y))\vee(U_B(x)\wedge U_A(y)))\wedge E(x,y)$ FO-transduces all bipartite half-graphs) and monadically dependent. Passing to $\cC:=\{G^{\mathrm{refl}}:G\in\cC_{\mathrm{simp}}\}$ preserves $(H_{t_0},\overline{M}_{t_0})$-freeness and monadic dependence (as $G^{\mathrm{refl}}$ is a $\emptyset$-transduction of $G$ via $E(x,y)\vee x=y$) with $c_0=1$, so Theorem~(thm:main) $(1)\Rightarrow(3)$ yields a nowhere dense simple class $\cH_{\mathrm{simp}}$ and $(\nu,\eta)$, whence $(\nu(x),\,\eta(u,w)\wedge u\neq w)$ FO-transduces $\cC_{\mathrm{simp}}$ from $\cH_{\mathrm{simp}}$. Since nowhere dense simple classes are co-matching-free and monadically stable~\cite{AA14} and FO-transductions compose, the Sparsification Conjecture holds if and only if every monadically stable simple class is FO-transducible from a co-matching-free monadically stable simple class.

## Verification and Acknowledgments

The language models Gemini 4 Neon, Claude Opus 5.5, and Gemini 4 Carbon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25321055>.

## References

- **[AA14]** H.~Adler and I.~Adler,
*Interpreting nowhere dense graph classes as a classical notion of model theory*,
European J. Combin. **36** (2014), 322--330.

- **[BS85]** J.~T. Baldwin and S.~Shelah,
*Second-order quantifiers and the complexity of theories*,
Notre Dame J. Form. Log. **26** (1985), no.~3, 229--303.

- **[DOOV96]** G.~Ding, B.~Oporowski, J.~Oxley, and D.~Vertigan,
*Unavoidable minors of large 3-connected binary matroids*,
J. Combin. Theory Ser. B **66** (1996), no.~2, 334--360.

- **[FPST19]** G.~Fabianski, M.~Pilipczuk, S.~Siebertz, and S.~Toru\'nczyk,
*Progressive algorithms for domination and independence*,
in 36th International Symposium on Theoretical Aspects of Computer Science (STACS 2019),
LIPIcs **126**, Schloss Dagstuhl, 2019, pp.~27:1--27:16,
doi:10.4230/LIPIcs.STACS.2019.27.

- **[MS26]** N.~M\"ahlmann and S.~Siebertz,
*Existential positive transductions of sparse graphs*,
arXiv:2601.15890 (2026).

- **[NOdM12]** J.~Ne\v{s}et\v{r}il and P.~Ossona de Mendez,
*Sparsity: Graphs, Structures, and Algorithms*,
Algorithms and Combinatorics **28**, Springer, 2012.

- **[NOdMPRS21]** J.~Ne\v{s}et\v{r}il, P.~Ossona de Mendez, M.~Pilipczuk, R.~Rabinovich, and S.~Siebertz,
*Rankwidth meets stability*,
in Proceedings of the 2021 ACM-SIAM Symposium on Discrete Algorithms (SODA),
SIAM, 2021, pp.~2014--2033.

- **[OdM21]** P.~Ossona de Mendez,
*First-order transductions of graphs (Invited Talk)*,
in 38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021),
LIPIcs **187**, Schloss Dagstuhl, 2021, pp.~2:1--2:7.

- **[Pil25]** M.~Pilipczuk,
*Graph classes through the lens of logic*,
arXiv:2501.04166 (2025).

- **[Ram30]** F.~P. Ramsey,
*On a problem of formal logic*,
Proc. London Math. Soc. (2) **30** (1930), no.~1, 264--286.

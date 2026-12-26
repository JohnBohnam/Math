# Equal lists are the worst from 7Δ on

**Theorem.** Let $G$ be a finite simple graph with maximum degree at most $\Delta$, and let $q\ge 7\Delta$. Among all ways to give every vertex a list of $q$ colours, equal lists leave the fewest proper colourings.

In the usual notation, the list colour function equals the chromatic polynomial: $P_\ell(G,q)=P(G,q)$ for every integer $q\ge 7\Delta(G)$.

The best earlier bound we know of is $q\ge 23.41\,\Delta$ for $\Delta\ge 3$, by [Zhang and Dong (September 2026)](https://arxiv.org/abs/2609.08540). Their theorem also gives a lower bound on the surplus when the lists differ; ours does not. Our literature search was short, so please open an issue if you know a better bound.

- [PROOF.md](PROOF.md): the proof, about two pages.
- [WorstLists/Statement.lean](WorstLists/Statement.lean): the formal statement.
- [WorstLists/Main.lean](WorstLists/Main.lean): the formal theorem `equalListsWorst`.

## Checking the Lean proof

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

The build prints the axioms used: `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`. The formal proof follows PROOF.md, except that it defines the coefficients $a(B)$ by exploring vertices one at a time and counts trees by induction on edges.

## How this was made

The proof was found, written and formalized by Anthropic's Claude Opus 5.6 on 26 December 2026, as part of a project on when equal lists are the worst. A person posed the general question; the bound and the proof came from the model. Lean has checked the formal proof. **No human mathematical review of the written proof is claimed.**

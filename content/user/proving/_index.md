---
title: "2. Working with the Prover"
weight: 20
approved: none
---

This chapter covers KeY's user interface features for day-to-day
(interactive) proving:

- **[The Taclet Match Dialog](taclet-match-dialog/)** — complete and apply a
  taclet interactively: see how it matched the sequent, instantiate the
  remaining schema variables, and preview the result before you apply.
- **[Excluding Goals from Automation](interactive/)** — mark open goals
  as *interactive* so the automated strategy leaves them alone while you
  work on the interesting ones.
- **[Proof Exploration](exploration/)** — try out "what if" changes to a
  sequent (adding/editing formulas) without compromising the soundness of
  your proof.
- **[Comparing Proof Nodes](node-diff/)** — diff a proof node with its
  parent to see what a rule application changed.
- **[Linearized Proof Tree](proof-tree-linear-mode/)** — an alternative,
  linear rendering of the proof tree.
- **[Proof Caching](proof-caching/)** — automatically close goals by
  reusing previously completed proofs.
- **[Proof Slicing](proof-slicing/)** — analyze which proof steps were
  actually necessary and derive a smaller proof.
- **[Universe Types](universe-types/)** — facilitate framing proofs with Universe 
  Types and an external type checker instead of Dynamic Frames.
- **[Treatment of Final Fields](final-fields)** — use the heap-independent encoding of final fields for easier verification.
- **[Migrating from KeY 2 to KeY 3](migration-key-3)** — find out what changed between KeY 2.x and 3.0, and what needs to be taken into account when migrating your specifications and .key/.proof files.

Many of these features are implemented as *GUI extensions*; developers can
add their own — see [GUI extensions](../../devel/extending/gui-extensions/) in the
Developer Guide.

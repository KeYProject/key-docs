---
title: "User Guide"
weight: 10
approved: none
---

Welcome to the **KeY user documentation**. This guide covers everything you
need to *use* KeY for the deductive verification of Java programs — from
installation to advanced proof scripting. (Information on extending or
contributing to KeY can be found in the [Developer Guide](../devel/).)

## How this guide is organized

The chapters are arranged so that they can be read front to back:

1. **[Getting Started](getting-started/quicktour/)** — install KeY, load a
   JML-annotated Java program, and run your first proofs. Start here if
   you are new to KeY.
2. **[Working with the Prover](proving/)** — day-to-day (interactive) proving,
   from GUI features such as the [taclet match dialog](proving/taclet-match-dialog/)
   and [comparing proof nodes](proving/node-diff/)
   to techniques aiding the proof search such as [proof caching](proving/proof-caching/)
   and the [Universe Type System](proving/universe-types/).
3. **Structuring Verification Projects** — the
   [classpath directive](projects/classpath/), dealing with
   [generics](projects/generics/), [user-defined data types](projects/adts/), and
   [JavaDL escapes in JML](projects/javadi-in-jml/).
4. **[Proof Scripts](proof-scripts/)** — make interactive proofs
   persistent, resilient, and reapplicable with KeY's scripting language.
5. **Bridges to Other Tools** — how to use and configure the bridges from KeY to other tools,
   such as [SMT solvers](smt/adding-smt-solvers/), [Isabelle/HOL](bridges/isabelle/),
   and [LLMs](bridges/llm/).
6. **Language Reference** — the grammars of [JML](language/jml-grammar/), the
   [KeY input language](language/key-grammar/), and KeY's
   [Java extensions](language/java-grammar/).
7. **Supported Language Features** — which Java features KeY can verify:
   the [Java coverage table](features/java-coverage/).
8. **[FAQ](faq/)** — answers to common problems.

The **[Migrating from KeY 2 to KeY 3](migration-key-3/)** guide explains how to
carry existing proofs and specifications over to KeY 3. The
**[Release Notes](release-notes/)** list what changed in each KeY release.

See also **[Treatment of Final Fields](final-fields/)**, which explains how KeY
3.0 models `final` fields and how to switch back to the legacy heap treatment.

## Learn more

Additional information is available on the
[KeY Project homepage](https://key-project.org) or on our
[GitHub repository](https://github.com/KeYProject/key/), where you can find
the source code, development updates, and contribute to the project.

Happy proving!

## Disclaimer

Some content of these pages has been co-produced by AI agents, mainly as
summaries of other pages, publications or other sources.

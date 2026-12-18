---
title: "Universe Types"
author: "Daniel Grévent"
date_label: "December 2026"
weight: 80
approved: Wolfram Pfeifer and Daniel Grévent
---

KeY supports a flavor of a _Universe Type System_ that allows the user to specify memory contracts (a.k.a. "framing") differently than with 
Dynamic Frames. This is typically more concise and easier to read, and often easier to reason about. It is 
particularly suited to problems involving hierarchical data structures such as trees. 

{{< callout type="note" >}}
Currently, the Universe Type Annotations on arrays are type checked and can 
be loaded in KeY, but cannot be used in proofs, as there are no rules for them.
{{< /callout >}}

## Strict Universe Type System
The rules depend on the Strict Universe Type system (called UT$_s$ in the rest of the document), 
which is an ownership type system for Java. In UT$_s$, each object has a unique owner
that never changes during the object's lifetime. In the diagram above, the nodes represent 
objects and the arrows represent references to objects. The boxes that are attached to certain 
objects contain all objects that they transitively own.

<img src="./types.svg" alt="Universe Types" width="400">

To guarantee that the ownership relation is never invalidated, it is not allowed 
to have arbitrary references to objects. Instead, the Type system includes multiple 
kinds of references which specify the ownership relation between the pointing 
object and the object pointed to. The supported kinds of references are:

* *$\color{#FFBF80}{\text{rep}}$*: `this` owns the other object (orange in the diagram).
* *$\color{#80BFBF}{\text{peer}}$*: `this` and the other object have the same owner (teal in the diagram).
* *$\color{#F29AC2}{\text{dom}}$*: `this` transitively owns the other object (pink in the diagram).
* *$\color{#8080FF}{\text{payload}}$*: There is no ownership relation (that is known at this point in the program),
  but `this` cannot do anything with this reference, except check for equality (blue in the diagram).


{{< callout type="note" >}}
UT$_s$ is an extension of the type system presented in [Generic Universe Types, Dietl et al., ECOOP 2007](https://doi.org/10.1007/978-3-540-73589-2_3).
See [here](https://pm.inf.ethz.ch/publications/DietlDrossopoulouMueller07a.pdf) for a PDF and https://github.com/opprop/universe for the type checker implementation.
{{< /callout >}}

### Universe Type Checker
There is a [Type Checker](https://github.com/PiIsRational/universe) implementation for 
UT$_s$, which supports all reference types listed above. The reference kind is 
written using Java Annotations. So a small example of the type system in use would be:
```java
import universe.qual.*;

class Node {
    @Rep Node down;
    @Peer Node sibling;
}
```

The import statement is needed, such that later KeY and the Universe Type Checker can properly
find the Annotations. The package `universe.qual` also includes the `Dom`, `Payload` and 
`RepOnly` annotations. The annotations can be found 
[here](https://github.com/PiIsRational/universe/tree/master/src/main/java/universe/qual). 
Note, that there are more annotations than the ones listed above. These other annotations 
are only needed by the type checker and should not be used. 

#### RepOnly
The Type checker also has support for the `@RepOnly` annotation. It can be added to 
methods (similarly to `@Pure`) and means that the method does not access any _peer_ objects. 
Practically this means that methods with the `@RepOnly` annotation can only access _rep_ objects,
`this` and can only call `@RepOnly` methods on `this`.

## Universe Theory
The Universe Rules make use of the ownership relation expressed by the Java Annotations 
to reason about the objects on the heap. The following constructions are used to track 
the ownership relation between objects:

* `owner(Object) -> Object`: the function mapping an object to its owner.
* `dominates(Object, Object)`: the first object transitively owns the second object 
    (similar to a *dom* reference).
* `undom(Object, Object)`: neither object dominates the other, which means that they 
    cannot access each other through _rep_, _peer_ or _dom_ references.

Now, we would like to look at the diagram below. Here objects are still represented by nodes,
but the ownership relation is directly represented by the edges going from one node to the node 
below it. 

<img src="./theory.svg" alt="Universe Theory" width="400">

We would like to exemplify the `dominates` and the `undom` predicates in relation to 
$\color{#80BFBF}{o_8}$. Here, the objects that are dominated by $\color{#80BFBF}{o_8}$ are the 
objects coloured in $\color{#F29AC2}{\text{pink}}$. Note, that because of the available reference 
types in UT$_s$, these objects cannot modify $\color{#80BFBF}{o_8}$, since they can at most have
a _payload_ reference to it. Conversely, the objects that are dominating $\color{#80BFBF}{o_8}$,
which are coloured in $\color{#FFBF80}{\text{orange}}$ cannot be modified by $\color{#80BFBF}{o_8}$.
This leaves all objects coloured in $\color{#8080FF}{\text{blue}}$, which neither dominate nor 
are dominated by $\color{#80BFBF}{o_8}$. These are the objects, that are undom to $\color{#80BFBF}{o_8}$.

To help with heap reasoning there is also a function that maps every object to a generic footprint
called `createdRepfp(Heap, Object) -> LocSet`. The location corresponding to an object contains itself 
and all dominated and created locations in relation to the object. This footprint has the advantage, 
that disjointness is very simple to show, since two `createdRepfp`s are disjoint iff the two objects 
they come from are _undom_.

### RepOnly
The methods with `@RepOnly` annotations can only access objects in `repfp`, which is the superset of 
`createdRepfp`, that does not require for objects to be created. Therefore, all methods annotated with 
`@RepOnly` get an additional _assignable\_free_ clauses with the complement of `repfp`. This effectively
means that a method with _assignable_ `createdRepfp` have very little to show, since this is equivalent
to having to show the union of both location sets is assignable, which is almost all objects. 
[Here](https://github.com/KeYProject/key/pull/3188) are more details on the semantics of _assignable\_free_.

## Workflow
The following figure displays the expected workflow of using KeY with the Universe Rules.
In the figure, the text in $\color{#8080FF}{\text{blue}}$ corresponds to the new steps. The 
smileys represent steps done by the user, the cogs symbolize steps done by a program and 
the KeY logo is used for steps done in KeY.

<img src="./workflow.svg" alt="Workflow" width="800">

Note that the universe rules are part of KeY and nothing specific needs to be done to use them.

### Tree
We want to exemplify the workflow shown above with the following `Tree` data structure. Since 
a tree should be free of cycles we can make the left and right references _rep_. We still need 
the invariant that `left != right`, since _rep_ references may alias. Additionally, we make 
`createdRepfp` accessible to the invariant which is correct, since there are no _peer_ references 
in `Tree`. The main invariant for `Tree`, is that it matches the field `t`, which is an ADT 
version of the tree.
```java
import universe.qual.Rep;
import universe.qual.RepOnly;

class Tree {
    @Rep Tree /*@nullable*/ left = null;
    @Rep Tree /*@nullable*/ right = null;
    int value;

    //@ public ghost \dl_tree t;
    //@ public invariant t == \dl_Node(
    //@     left == null ? \dl_Leaf() : left.t, 
    //@     value, 
    //@     right == null ? \dl_Leaf() : right.t);
    
    //@ public invariant left != null ==> \invariant_for(left);
    //@ public invariant right != null ==> \invariant_for(right);

    //@ public invariant left != null && right != null ==> right != left; 

    //@ public accessible \inv: \dl_createdRepfp(this) \measured_by \dl_tree_count(t);
}
```

Now we port our attention to the following procedure which given an integer, 
returns true iff there is a node in the tree that contains this integer. In 
the specification, we simply require that the output matches the equivalent 
definition for the ADT. Since this is a recursive method, we need a `measured_by`
clause. In this case the measure is simply the number of nodes in the tree.
Now for the interesting part. Since our method only accesses the left and right 
fields, which are _rep_, we can mark it with `@RepOnly`. Note, that we still need
`accessible` and `assignable` clauses here.
```java
/*@ public normal_behaviour
  @ ensures \result == \dl_tree_contains(t, v);
  @ measured_by \dl_tree_count(t), 0;   
  @ accessible \dl_createdRepfp(this); 
  @ assignable \strictly_nothing; */
@RepOnly
public boolean contains(int v) {
    if (value == v) return true;
    if (left != null && left.contains(v)) return true;
    if (right != null && right.contains(v)) return true;
    return false;
}
```

This example, including additional methods, is distributed with KeY and can be 
viewed [here](https://github.com/KeYProject/key/tree/main/key.ui/examples/universe/tree).

### Cell
Now we port our attention to the following `Cell` data structure. Note that 
we use the _payload_ references here since they allow the use of arbitrary 
objects without a constraint on their ownership. 
```java
import universe.qual.Payload;
import universe.qual.RepOnly;

public class Cell {
    //@ private invariant val == f;
    //@ public accessible \inv: \dl_createdRepfp(this);

    //@ ghost Object val;
    private @Payload Object f;

    /*@ normal_behaviour
      @ ensures \result == val;
      @ accessible \dl_createdRepfp(this);
      @ assignable \strictly_nothing; */
    @RepOnly
    public @Payload Object get() { return f; }

    /*@ normal_behaviour
      @ ensures val == v;
      @ assignable \dl_createdRepfp(this); */
    @RepOnly
    public void set(@Payload Object v) { /* ... */ }
}
```
The obvious problem of _payload_ references is that they cannot be casted 
back to a useful reference type. This, however, can still by accomplished by 
using generics like such:
```java
class Cell<T extends @Payload Object> { /* ... */ }
```
In this case, one could create a `Cell<@Rep Object>` and use it normally, 
even if inside the cell the ownership is not tracked. One would have to 
typecheck the cell example with the generics and afterward remove them 
in a sound way. In the example we stay in the simple case without generics.
Now we are interested in proving the following method,
```java
/*@ normal_behaviour 
  @ requires c1 != c2;
  @ requires c2.get() == a;
  @ requires \invariant_for(c2) && \invariant_for(c1);
  @ ensures c2.get() == a && c1.get() == c; */
public void use(@Rep UniverseCell c1, @Rep UniverseCell c2) {
    c1.set(b);
    c2.set(c);
    c1.set(c);
    c2.set(a);
}
```
where `a`, `b` and `c` are some objects. We can see that the specification of 
the method and the Cell is very similar to that of the tree. Here again this example, 
including additional methods is distributed with KeY and can be viewed 
[here](https://github.com/KeYProject/key/tree/main/key.ui/examples/universe/cell).

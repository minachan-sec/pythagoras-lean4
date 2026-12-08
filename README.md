# The Pythagorean theorem in Lean 4, explained for humans

This repository contains a complete, machine checked proof of the
Pythagorean theorem in Lean 4, plus a plain English explanation of the
proof, of Lean itself, and of where Lean is used in the real world.

Everything is in one file, `Pythagoras.lean`.

Public repository: https://github.com/minachan-sec/pythagoras-lean4

## How to check the proof

You need Lean 4, version v4.15.0 (installed with elan, from
leanprover/lean4). Mathlib is not required: the proof uses only Lean
core, so there is no Mathlib version to pin and nothing else to build.

Run exactly this command in this directory:

```
lean Pythagoras.lean
```

The command succeeds silently except for three lines at the end, which
report the axioms each main theorem depends on. Those lines list only
the standard axioms built into Lean itself (propext and Quot.sound).
There is no `sorry` anywhere in the file, and no new axioms are added:
if a proof were unfinished, the report would list `sorryAx` instead.

## 1. The proof, step by step

### The statement

Forget triangles for a moment and think in coordinates, the way analytic
geometry does in high school. A point in the plane is a pair of numbers,
like (3, 4). A vector is also a pair of numbers: it tells you how far to
move horizontally and vertically.

In the file, points and vectors are pairs of integers (`Vec := Int × Int`).
Integers are enough because the algebra of the proof is identical for
integers, rationals and reals, and integers let the file depend on
nothing beyond Lean core. Squared lengths are used throughout, so no
square roots ever appear.

Three definitions do all the geometric work:

* `dot u v` is the dot product, `u.1 * v.1 + u.2 * v.2`. The key fact
  from geometry: two vectors are perpendicular exactly when their dot
  product is zero.
* `normSq v` is the squared length of a vector, defined as `dot v v`,
  so `normSq (x, y) = x * x + y * y`.
* `distSq p q` is the squared distance between two points, defined as
  the squared length of the difference vector `q - p`.

### The engine: perpendicular vectors

The heart of the proof is the theorem `normSq_add_of_perpendicular`:

> If `dot u v = 0`, then `normSq (u + v) = normSq u + normSq v`.

Here is why it is true, in ordinary algebra. Write `u = (u1, u2)` and
`v = (v1, v2)`. The squared length of the sum is

```
(u1 + v1)^2 + (u2 + v2)^2
```

The file first proves the one expansion step everything rests on,
`sq_add_int`: the square of a sum expands as

```
(x + y) * (x + y) = x * x + y * y + 2 * (x * y)
```

Applying that expansion to both coordinates gives

```
normSq (u + v) = normSq u + normSq v + 2 * dot u v
```

The last term, `2 * dot u v`, is called the cross term. Now the
hypothesis enters: the vectors are perpendicular, so `dot u v = 0`,
the cross term is `2 * 0 = 0`, and it disappears. What remains is
exactly the claim. In the Lean proof this is the line
`rw [expand, h, Int.mul_zero, Int.add_zero]`: rewrite with the
expansion, rewrite with the perpendicularity hypothesis `h`, and then
clean up the resulting `2 * 0` and `+ 0`.

Notice what this argument really says: Pythagoras is not a mysterious
fact about triangles. It is the statement that the cross term in a
squared length vanishes precisely when the two sides are perpendicular.
Perpendicularity and the theorem are two faces of the same equation.

### From vectors to the triangle

The theorem `pythagoras` turns the vector statement into the classical
one. Take the right triangle with vertices

```
O = (0, 0),   A = (a, 0),   B = (a, b)
```

The right angle is at A: the leg from O to A runs horizontally and the
leg from A to B runs vertically. Read the legs as vectors:

* `u = (a, 0)`, the vector from O to A,
* `w = (0, b)`, the vector from A to B.

Three small facts are checked in the proof:

1. The legs are perpendicular: `dot u w = a * 0 + 0 * b = 0`
   (the proof step `hperp`).
2. The hypotenuse vector, from O to B, is the sum of the leg vectors:
   `(a, b) - (0, 0) = (a, 0) + (0, b)` (the step `hsum`). Walking along
   both legs, first horizontally then vertically, lands you exactly at
   the far corner, which is the geometric content of vector addition.
3. Each side length squared is a `distSq`, which by definition is a
   `normSq` of a difference vector (the steps `hleg1`, `hleg2`, `hhyp`).

Feeding facts 1 and 2 into the vector theorem gives
`normSq (u + w) = normSq u + normSq w`, and fact 3 translates that back
into distances:

```
distSq O B = distSq O A + distSq A B
```

squared hypotenuse equals squared leg plus squared leg.

Finally, `pythagoras_classic` restates the result in the familiar
notation: `distSq (0, 0) (a, b) = a ^ 2 + b ^ 2`. The file also checks
the 3-4-5 triangle by direct computation (`decide`): 9 + 16 = 25.

One honest remark about scope: the formal statement is proved for
integer coordinates. The proof steps, the expansion and the vanishing
cross term, are pure algebra and are word for word the proof for real
coordinates as well; only the number system in the statement changes.
Formalizing it over the reals is the same file with `Int` replaced by
the real numbers from Mathlib.

## 2. Lean for complete beginners

### What a proof assistant is

Lean is a proof assistant: a program that checks mathematical proofs
with total strictness. When you write a proof in Lean, you are not
writing an essay that a human judges plausible. You are building an
object that a small, trusted program, the kernel, verifies step by
step. If any step does not follow, Lean refuses to accept the proof.
There is no hand waving, no "it is obvious that", and no relying on a
diagram looking right.

Lean is also a programming language. The same file can contain
definitions, computations and proofs, and the example in this file that
checks the 3-4-5 triangle with `decide` is literally the computer
computing both sides and comparing them.

### Types and propositions

Every value in Lean has a type: `3 : Int`, `(3, 4) : Int × Int`, and so
on. The twist is that a mathematical statement is also a type. The
statement "the squared hypotenuse equals a squared plus b squared" is
a type, and a proof of the statement is a value of that type. When Lean
shows a theorem declaration like

```
theorem pythagoras (a b : Int) : distSq (0, 0) (a, b) = ...
```

it is saying: for any integers `a` and `b`, produce a value of the type
after the colon, that is, a proof of that equation. Curry and Howard
gave this correspondence its famous summary: propositions are types,
proofs are programs.

### Tactics

Writing proof terms by hand is painful, so proofs are usually built
with tactics: small commands that transform the current goal. The
proofs in this file use a handful:

* `show` restates the goal in a more convenient but equal form, for
  example unfolding a definition so the real work becomes visible.
* `rw [h]` rewrites: it replaces occurrences of the left side of an
  equation `h` with the right side, everywhere in the goal. Most steps
  in this file are rewrites with basic facts like `Int.mul_zero`
  (anything times zero is zero) or with the expansion lemma.
* `have h : ... := ...` proves a side fact first and then uses it,
  exactly like a lemma inside a paper proof.
* `ac_rfl` finishes goals that are true purely by rearranging sums
  with associativity and commutativity, the "tidy up the algebra"
  step.
* `decide` evaluates a concrete claim by computation.

A tactic proof is best read as a recipe the author wrote, which Lean
executes to build the actual proof term, which the kernel then checks.

### The kernel

The kernel is the small core of Lean that does the final checking. It
knows a short list of rules and verifies that a proof term really has
the claimed type, expanding definitions where needed. Tactics,
libraries and clever automation are all untrusted helpers: whatever
they produce must still pass the kernel. This is why the `#print
axioms` check at the end of the file matters. It asks the kernel what
the finished theorems rest on. An unfinished proof would show up as a
dependence on `sorryAx`, the axiom that `sorry` secretly adds. This
file shows only Lean's built in standard axioms, so the proofs are
complete.

### What Mathlib is

Mathlib is the large community mathematics library for Lean: hundreds
of thousands of theorems covering algebra, analysis, geometry,
topology, number theory and more, all checked by the same kernel. Most
real formalization projects import Mathlib and build on it, and the
Pythagorean theorem for real Euclidean geometry is already in there.
This entry deliberately does the opposite: it proves the theorem from
scratch with Lean core only, so that every step, including the algebra
lemmas a Mathlib user would get for free, is visible in one short file
that anyone can check in a second.

## 3. Where Lean is used beyond this theorem

* **Research mathematics.** Large modern results have been formalized
  in Lean with Mathlib, including work connected to the Liquid Tensor
  Experiment (perfectoid spaces), formalized proofs in sphere eversion,
  and ongoing projects on deep conjectures. Formalization stress tests
  proofs in a way refereeing cannot, and sometimes finds real gaps.
* **Software verification.** Programs can be proved correct against a
  specification: a compiler pass, a protocol implementation or a smart
  contract can carry a machine checked guarantee that it never breaks
  its rules, instead of relying only on testing.
* **Hardware verification.** The same approach applies to circuits and
  processor designs, where a bug shipped in silicon is permanent.
* **Cryptography.** Cryptographic protocols and primitives are proved
  to meet their security definitions, and verified implementations
  remove whole classes of implementation mistakes.
* **AI theorem proving.** Lean is now a standard benchmark and training
  ground for AI systems that propose proofs, because the kernel gives
  instant, unambiguous feedback on whether an attempt is right.
* **Teaching.** Students get immediate feedback on every proof step,
  and the discipline of stating everything precisely makes the logic
  of an argument concrete.

## Files

* `Pythagoras.lean`: the complete proof, with the axiom report at the
  end. Lean v4.15.0, core only, no Mathlib dependency.
* `README.md`: this explanation.

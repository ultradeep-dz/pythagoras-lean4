# The Pythagorean Theorem in Lean 4

A complete proof that compiles with no errors, no `sorry`, and no new
axioms. It uses **Lean 4 core only**: no Mathlib, so the file checks in
seconds with a bare `lean Pythagoras.lean`.

**Lean 4.15.0** · no dependencies

To check it:

```bash
lean Pythagoras.lean
```

Expected output: nothing. Silence means the kernel accepted every proof.

The last four lines of the file run `#print axioms` on each theorem. They
report `[propext, Quot.sound]`, which are Lean's built in axioms. A line
showing `sorryAx` or a custom axiom would mean the proof is worthless.

## What is proved

Four theorems, all in `Pythagoras.lean`:

1. `pythagorean`: if `u` and `v` are orthogonal, then `‖u + v‖² = ‖u‖² + ‖v‖²`
2. `pythagorean_converse`: the converse, which is the direction used as a test
3. `three_four_five_numbers`: the 3-4-5 triangle, worked out numerically
4. `pythagorean_triangle`: the textbook version, about three points with a right angle at one of them

## The setup

A plane point is a pair of integers. Everything is built by hand, so
nothing is hidden:

```lean
structure Vec where
  x : Int
  y : Int
```

Addition, negation, subtraction, the dot product and squared length are
each a few lines. Two definitions carry all the meaning:

```lean
def dot (u v : Vec) : Int := u.x * v.x + u.y * v.y
def Orthogonal (u v : Vec) : Prop := dot u v = 0
```

`dot` is the only operation that sees an angle. `Orthogonal` turns "right
angle" into an equation. Every geometric fact in this file is one of
those two definitions plus algebra, and that is exactly the content of the
theorem.

The integers are used rather than the reals because multiplication there
is exact and Lean's `omega` decides linear arithmetic over it. Squared
length is what the statement needs; a square root is never taken, so no
irrational number appears and the identity stays integral.

## The proof, step by step

The whole theorem rests on one expansion:

```lean
theorem normSq_add (u v : Vec) :
    normSq (add u v) = normSq u + 2 * dot u v + normSq v := by
  unfold normSq dot
  simp only [add]
  simp only [Int.add_mul, Int.mul_add, Int.add_assoc, Int.add_comm,
             Int.add_left_comm, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have h1 : u.x * (v.x * 2) = 2 * (u.x * v.x) := by ac_rfl
  have h2 : u.y * (v.y * 2) = 2 * (u.y * v.y) := by ac_rfl
  rw [h1, h2]
  omega
```

Read it as three moves.

**Unfold.** `unfold normSq dot` and `simp only [add]` replace the abstract
vectors with their coordinates. The goal becomes an identity in the four
integers `u.x u.y v.x v.y`. Nothing geometric is left; this is now pure
arithmetic on numbers.

**Expand.** The `simp only` list is the distributive, associative and
commutative laws for integer multiplication and addition. Applying them
turns both sides into sums of monomials: `u.x * u.x`, `u.x * v.x`,
`v.y * v.y`, and so on. This is the step where `(a + b)² = a² + 2ab + b²`
actually happens, and it is why the theorem is true: the cross terms are
exactly the coordinates of the dot product.

**Reconcile the cross term.** After expansion both sides still disagree
about how the factor `2` is bracketed: one has `u.x * (v.x * 2)`, the
other `2 * (u.x * v.x)`. Those are equal by associativity and
commutativity alone, which is precisely what `ac_rfl` proves. Two `have`
lines state the two facts and `rw` substitutes them.

`omega` finishes. It is Lean's decision procedure for linear integer
arithmetic, and by this point the goal is linear: both sides are sums of
monomials that match, so no search is needed.

The point of writing it this way is that there is no `ring` tactic in Lean
core. Everything is either a definition unfolding, a named algebraic law,
or a linear decision. A reader can follow every step without trusting an
automation black box.

**The theorem itself is then one substitution:**

```lean
theorem pythagorean (u v : Vec) (h : Orthogonal u v) :
    normSq (add u v) = normSq u + normSq v := by
  rw [normSq_add]
  unfold Orthogonal at h
  rw [h]
  omega
```

`normSq_add` produces `‖u‖² + 2·(u·v) + ‖v‖²`. Orthogonality says
`u·v = 0`, so the middle term becomes `2 * 0`. What remains is `x + 0 = x`,
which `omega` closes. That is the entire Pythagorean theorem: the right
angle exists only to delete the cross term.

This is worth sitting with. The law of cosines says
`c² = a² + b² - 2ab·cos θ`. The Pythagorean theorem is the special case
`cos 90° = 0`. Every proof of it, in any system, is a proof that one term
vanishes. Here that vanishing is visible on a single line.

## The converse

```lean
theorem pythagorean_converse (u v : Vec)
    (h : normSq (add u v) = normSq u + normSq v) : Orthogonal u v := by
  unfold Orthogonal
  rw [normSq_add] at h
  have hcancel : 2 * dot u v = 0 := by omega
  have htwo : (2 : Int) ≠ 0 := by decide
  exact (Int.mul_eq_zero.mp hcancel).resolve_left htwo
```

This is the same expansion run backwards. From
`‖u‖² + 2·(u·v) + ‖v‖² = ‖u‖² + ‖v‖²` cancel the two squared norms and
`2·(u·v) = 0` follows. Since `2 ≠ 0`, the product vanishes only if the dot
product does.

Most statements give only the forward direction. The converse is the one
that is useful in practice: measure three sides, check `a² + b² = c²`, and
you have found a right angle without measuring any angle. Builders have
used it that way for millennia, and the 3-4-5 rope trick is this theorem
used as a tool.

## The 3-4-5 triangle

```lean
def legA : Vec := ⟨3, 0⟩
def legB : Vec := ⟨0, 4⟩

theorem legs_orthogonal : Orthogonal legA legB := by
  unfold Orthogonal dot legA legB
  decide

theorem three_four_five :
    normSq (add legA legB) = normSq legA + normSq legB :=
  pythagorean legA legB legs_orthogonal

theorem three_four_five_numbers : normSq (add legA legB) = 25 := by
  rw [three_four_five]
  unfold normSq dot legA legB
  decide
```

The legs lie on the two axes, so their dot product is `3 * 0 + 0 * 4 = 0`
and `decide` settles it by computation. Applying the theorem then gives
the identity, and unfolding the numbers gives `25`, which is `5²`.

## The triangle version

The textbook statement is about three points, not two vectors, so the
bookkeeping is about which endpoint is subtracted from which:

```lean
theorem pythagorean_triangle (A B C : Vec)
    (h : Orthogonal (sub A B) (sub C B)) :
    normSq (sub A C) = normSq (sub A B) + normSq (sub B C) := by
  rw [decomp A B C]
  have hflip : Orthogonal (sub A B) (sub B C) := by
    unfold Orthogonal at h ⊢
    rw [neg_swap B C, dot_neg_right, h]
    omega
  exact pythagorean (sub A B) (sub B C) hflip
```

Two helper lemmas do the work. `decomp` proves
`A - C = (A - B) + (B - C)`: the hypotenuse vector is the sum of the two
legs, which is true coordinatewise. `neg_swap` proves
`B - C = -(C - B)`, and `dot_neg_right` says negating one argument flips
the sign of the dot product. Since the hypothesis is stated for `C - B`
and the decomposition produces `B - C`, one sign flip is needed, and it
costs nothing because `-0 = 0`.

With the vectors lined up, the general theorem applies directly. This is
why proving the vector version first is worth the effort: the triangle
case is the vector case plus sign bookkeeping, and the geometry is done
once.

## What a proof assistant is

A proof assistant is a program that checks mathematical arguments by
machine, and the essential idea is that it does not trust you.

**The kernel.** Lean has a small core that knows only a handful of
primitive rules of logic and type theory. Everything you write must reduce
to those rules. If the kernel accepts a proof, the theorem follows from
the axioms; if it rejects, the proof is wrong and no amount of confidence
changes that. This is why the `#print axioms` lines at the bottom of the
file matter: they show what the kernel actually used. Ours shows
`propext` and `Quot.sound`, which are Lean's standard built in axioms.

**Types are propositions.** In Lean a mathematical statement is a type and
a proof of it is an element of that type. `‖u + v‖² = ‖u‖² + ‖v‖²` is a
type; proving the theorem means constructing a term inhabiting it. This is
the Curry-Howard correspondence, and its practical consequence is that
proving a theorem and writing a program are the same activity. It is also
why Lean can check code and mathematics with one kernel.

**Tactics build terms.** Nobody writes proof terms by hand, so Lean
provides tactics: small programs that inspect the current goal and emit
the next piece of the proof term. `simp only [...]` rewrites with a given
list of lemmas and nothing else, which is deliberately predictable.
`rw [h]` substitutes equals for equals. `omega` decides linear integer
arithmetic. `decide` closes goals that reduce to a computation on concrete
values. `ac_rfl` proves equalities that hold by associativity and
commutativity alone. A tactic proof is a script; Lean runs it, builds the
term behind the scenes, and hands the term to the kernel.

**The trust boundary.** Tactics may be enormous, slow, and clever. The
kernel is tiny and auditable. A bug in a tactic can make it fail to prove
something, but it cannot make it prove a false statement, because the
kernel re-checks the term. That is the whole safety argument, and it is
why proof assistants are used where being wrong is unacceptable.

**`sorry`** is a placeholder that closes any goal and emits a warning. It
is how people sketch proofs before filling them in. A file with `sorry`
proves nothing. The requirement "no `sorry`" exists precisely because a
`sorry`-laden file otherwise looks complete, and the `#print axioms` check
is how you catch it: `sorry` shows up as `sorryAx`.

**Mathlib** is Lean's mathematics library, over a million lines covering
analysis, algebra, topology and more, written by several hundred
contributors. It is where `ring`, `linarith` and most named theorems live.
This file deliberately avoids it: the proofs are longer than a Mathlib
version would be, but every step is visible and the file has no
dependencies at all.

## Where Lean is used beyond this

**Research mathematics.** The Liquid Tensor Experiment formalised a
serious theorem in condensed mathematics to verify a proof that had taken
a decade and a large collaboration. Kevin Buzzard's Xena project
formalises undergraduate and olympiad mathematics. Formalisation catches
the gaps that peer review misses, and those gaps are not rare.

**Software and hardware.** CompCert is a C compiler whose optimisations
are proved correct. seL4 is a microkernel with a machine checked proof of
functional correctness. Both rely on the same family of type theory Lean
uses.

**Cryptography.** Proofs that an implementation matches its specification,
where a subtle error means total loss of security. A machine checked proof
eliminates an entire class of vulnerabilities rather than testing for them.

**AI theorem proving.** Lean is the standard benchmark for machine
reasoning in mathematics. Models are trained and evaluated on proving Lean
theorems, with the kernel as an automatic judge that cannot be argued
with. This is one of the few AI domains with a hard, incorruptible
verifier, and it is why Lean rather than a natural language corpus is the
usual target.

**Teaching.** A proof assistant gives instant, unambiguous feedback.
Either the proof compiles or the step is wrong, and the error message
points at the line. For a student, that resolves the most common confusion
in mathematics, which is not knowing whether an argument is valid.

## Files

- `Pythagoras.lean`: the proof, four theorems, no dependencies
- `README.md`: this document

## Verifying

```bash
lean --version          # expect 4.15.0
lean Pythagoras.lean    # expect no output
```

No output means every proof was accepted and every axiom check passed.

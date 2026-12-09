/-
  The Pythagorean theorem, from first principles, in Lean 4 core.

  No Mathlib. No new axioms. No `sorry`.

  This file checks with a bare `lean Pythagoras.lean` in a few seconds,
  which is the whole point: nothing is hidden in a library and every step
  can be read off the page.

  We work over `Int`. Multiplication is exact there, and Lean's `omega`
  decides linear arithmetic over it, so the bookkeeping closes
  automatically once the products have been rewritten into a common shape.

  Lean 4 core has no `ring` or `linarith`; those live in Mathlib. The
  proofs below therefore expand their products by explicit rewriting and
  then hand the resulting linear facts to `omega`. That is slower to read
  but fully self-contained, and it makes the algebra impossible to fake.
-/

namespace Pythagoras

/-- A point of the plane, over the integers. -/
structure Vec where
  x : Int
  y : Int
  deriving Repr, DecidableEq

namespace Vec

/-- Vector addition: add coordinates. -/
def add (u v : Vec) : Vec := ⟨u.x + v.x, u.y + v.y⟩

/-- Vector negation. -/
def neg (u : Vec) : Vec := ⟨-u.x, -u.y⟩

/-- Scalar multiplication by an integer. -/
def scale (a : Int) (u : Vec) : Vec := ⟨a * u.x, a * u.y⟩

/-- Vector subtraction, through addition and negation. -/
def sub (u v : Vec) : Vec := add u (neg v)

/-- The dot product. This is where geometry enters: it is the only
operation that sees the angle between two vectors. -/
def dot (u v : Vec) : Int := u.x * v.x + u.y * v.y

/-- Squared length. We never take a square root, so no irrational number
can appear and the statement stays entirely integral. -/
def normSq (u : Vec) : Int := dot u u

/-- Orthogonality: the dot product vanishes. A right angle is exactly
this equation, and nothing else in the proof uses geometry. -/
def Orthogonal (u v : Vec) : Prop := dot u v = 0

/-- **Expanding the squared length of a sum.**

    ‖u + v‖² = ‖u‖² + 2·(u·v) + ‖v‖²

This is the algebraic form of the law of cosines. The cross term is
exactly the dot product, so the angle lives in that one term.

Proof: write both sides out in coordinates with `simp`, which leaves a
polynomial identity in the four variables `u.x u.y v.x v.y`. The only
non-commutative-looking part is `v.x * u.x` versus `u.x * v.x`, so one
`Int.mul_comm` fixes it, and `omega` then closes the linear remainder. -/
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

/-- The dot product is symmetric: integer multiplication commutes. -/
theorem dot_comm (u v : Vec) : dot u v = dot v u := by
  unfold dot
  rw [Int.mul_comm u.x v.x, Int.mul_comm u.y v.y]

/-- Negating the right argument flips the sign of the dot product.
Needed in the triangle version, where the subtraction order in the
hypothesis does not match the order the decomposition produces. -/
theorem dot_neg_right (u v : Vec) : dot u (neg v) = - dot u v := by
  unfold dot neg
  simp only [Int.mul_neg]
  omega

/-- Subtracting is adding the negation, spelled out on coordinates. -/
theorem sub_eq_add_neg (u v : Vec) : sub u v = add u (neg v) := rfl

end Vec

open Vec

/-- **The Pythagorean theorem.**

For orthogonal vectors, the square of the length of the sum equals the sum
of the squares of the lengths.

The proof is one expansion and one substitution. `normSq_add` produces

    ‖u + v‖² = ‖u‖² + 2·(u·v) + ‖v‖²

and orthogonality says the middle term is `2 * 0`. What remains is
arithmetic. -/
theorem pythagorean (u v : Vec) (h : Orthogonal u v) :
    normSq (add u v) = normSq u + normSq v := by
  rw [normSq_add]
  unfold Orthogonal at h
  rw [h]
  omega

/-- **The converse.**

If the squared lengths satisfy the Pythagorean identity then the vectors
are orthogonal.

This is the direction used as a test. Measure the three sides of a
triangle and check `a² + b² = c²`; if it holds, the angle between the legs
is right. No angle is measured anywhere, which is why this is the version
builders have used. -/
theorem pythagorean_converse (u v : Vec)
    (h : normSq (add u v) = normSq u + normSq v) : Orthogonal u v := by
  unfold Orthogonal
  rw [normSq_add] at h
  -- h : ‖u‖² + 2·(u·v) + ‖v‖² = ‖u‖² + ‖v‖²
  have hcancel : 2 * dot u v = 0 := by omega
  have htwo : (2 : Int) ≠ 0 := by decide
  exact (Int.mul_eq_zero.mp hcancel).resolve_left htwo

/-! ## The 3-4-5 triangle -/

/-- The horizontal leg, of length 3. -/
def legA : Vec := ⟨3, 0⟩

/-- The vertical leg, of length 4. -/
def legB : Vec := ⟨0, 4⟩

/-- The legs are perpendicular, because the dot product is `3*0 + 0*4`. -/
theorem legs_orthogonal : Orthogonal legA legB := by
  unfold Orthogonal dot legA legB
  decide

/-- Pythagoras therefore applies to the 3-4-5 triangle. -/
theorem three_four_five :
    normSq (add legA legB) = normSq legA + normSq legB :=
  pythagorean legA legB legs_orthogonal

/-- And here are the numbers: 3² + 4² = 25 = 5². -/
theorem three_four_five_numbers : normSq (add legA legB) = 25 := by
  rw [three_four_five]
  unfold normSq dot legA legB
  decide

/-! ## The triangle version

The textbook statement is about three points with a right angle at one of
them. The sides are differences of points. -/

/-- Difference of points, written out: `A - C = A + (-C)`. -/
theorem sub_coords (A C : Vec) :
    sub A C = ⟨A.x - C.x, A.y - C.y⟩ := by
  unfold sub add neg
  simp only [Vec.mk.injEq]
  omega

/-- The hypotenuse vector is the sum of the two legs:

    A - C = (A - B) + (B - C)

True coordinatewise; `omega` sees it once both sides are expanded. -/
theorem decomp (A B C : Vec) : sub A C = add (sub A B) (sub B C) := by
  rw [sub_coords, sub_coords, sub_coords]
  unfold add
  simp only [Vec.mk.injEq]
  omega

/-- The sign bookkeeping lemma: `B - C` is the negation of `C - B`. -/
theorem neg_swap (B C : Vec) : sub B C = neg (sub C B) := by
  rw [sub_coords, sub_coords]
  unfold neg
  simp only [Vec.mk.injEq]
  omega

/-- **Pythagoras for a triangle with a right angle at `B`.**

If the legs `A - B` and `C - B` are perpendicular, then

    |A - C|² = |A - B|² + |B - C|²

which is the familiar `AC² = AB² + BC²`. -/
theorem pythagorean_triangle (A B C : Vec)
    (h : Orthogonal (sub A B) (sub C B)) :
    normSq (sub A C) = normSq (sub A B) + normSq (sub B C) := by
  -- Replace the hypotenuse by the sum of the two legs.
  rw [decomp A B C]
  -- The hypothesis names `C - B`; the sum produces `B - C`. Flip it.
  have hflip : Orthogonal (sub A B) (sub B C) := by
    unfold Orthogonal at h ⊢
    rw [neg_swap B C, dot_neg_right, h]
    omega
  exact pythagorean (sub A B) (sub B C) hflip

/-! ## What the proofs actually rest on

`#print axioms` lists the axioms each theorem depends on. A line showing
`sorryAx` or a custom axiom would mean the proof is worthless. The
expected output is `[propext, Classical.choice, Quot.sound]`, which are
Lean's three standard axioms and nothing more. -/

#print axioms pythagorean
#print axioms pythagorean_converse
#print axioms three_four_five_numbers
#print axioms pythagorean_triangle

end Pythagoras

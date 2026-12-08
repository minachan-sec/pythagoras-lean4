/-
  The Pythagorean theorem in Lean 4 (core Lean only, no Mathlib).

  Statement, in coordinates: a point of the plane is a pair of integers,
  a vector is a pair of integers, and the squared length of a vector is
  computed with the dot product. If two vectors are perpendicular (dot
  product zero), then the squared length of their sum is the sum of their
  squared lengths. The classical theorem about a right triangle is the
  special case where the two perpendicular vectors are the legs.

  The same expansion is the heart of the theorem over the real numbers;
  integers are used here so that the file needs nothing beyond Lean core
  and can be checked with a single command:  lean Pythagoras.lean
  (Lean v4.15.0). No `sorry`, no extra axioms (see the #print axioms
  lines at the bottom).
-/

namespace Pythagoras

/-- A vector (or point) in the coordinate plane, with integer coordinates. -/
abbrev Vec := Int × Int

/-- Componentwise addition of vectors. -/
def addVec (u v : Vec) : Vec := (u.1 + v.1, u.2 + v.2)

/-- Componentwise subtraction of vectors. -/
def subVec (u v : Vec) : Vec := (u.1 - v.1, u.2 - v.2)

/-- The dot product of two vectors. Two vectors are perpendicular
    exactly when their dot product is zero. -/
def dot (u v : Vec) : Int := u.1 * v.1 + u.2 * v.2

/-- The squared length of a vector: the dot product of the vector
    with itself. Working with squared lengths keeps everything in
    the integers; no square roots are needed for the theorem. -/
def normSq (v : Vec) : Int := dot v v

/-- The squared distance between two points. -/
def distSq (p q : Vec) : Int := normSq (subVec q p)

/-- A square, written as a product. This lets the file state results
    with the usual `^ 2` notation while proving things about products. -/
theorem sq_eq (z : Int) : z ^ 2 = z * z := by
  rw [show (2 : Nat) = 1 + 1 from rfl, Int.pow_succ, Int.pow_succ,
    Int.pow_zero, Int.one_mul]

/-- Twice a number is the number added to itself. -/
theorem two_mul_int (z : Int) : 2 * z = z + z := by
  rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]

/-- Expanding the square of a sum: the one algebraic step that the
    whole theorem rests on. -/
theorem sq_add_int (x y : Int) : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
  have h1 : (x + y) * (x + y) = x * x + x * y + (y * x + y * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h2 : y * x = x * y := Int.mul_comm y x
  rw [h1, h2, two_mul_int]
  ac_rfl

/-- The general theorem, in vector form: if `u` and `v` are perpendicular,
    then the squared length of `u + v` is the sum of the squared lengths.
    The cross term `2 * dot u v` appears when the square is expanded,
    and perpendicularity is exactly the statement that it vanishes. -/
theorem normSq_add_of_perpendicular (u v : Vec) (h : dot u v = 0) :
    normSq (addVec u v) = normSq u + normSq v := by
  have expand : normSq (addVec u v)
      = normSq u + normSq v + 2 * dot u v := by
    show (u.1 + v.1) * (u.1 + v.1) + (u.2 + v.2) * (u.2 + v.2)
        = (u.1 * u.1 + u.2 * u.2) + (v.1 * v.1 + v.2 * v.2)
          + 2 * (u.1 * v.1 + u.2 * v.2)
    rw [sq_add_int, sq_add_int, two_mul_int (u.1 * v.1),
      two_mul_int (u.2 * v.2), two_mul_int (u.1 * v.1 + u.2 * v.2)]
    ac_rfl
  rw [expand, h, Int.mul_zero, Int.add_zero]

/-- The Pythagorean theorem for a right triangle, in coordinates.
    The triangle has vertices (0, 0), (a, 0) and (a, b). The right angle
    is at (a, 0): the leg from (0, 0) to (a, 0) is horizontal and the leg
    from (a, 0) to (a, b) is vertical. The theorem says that the squared
    length of the hypotenuse, from (0, 0) to (a, b), equals the sum of
    the squared lengths of the two legs. -/
theorem pythagoras (a b : Int) :
    distSq (0, 0) (a, b) = distSq (0, 0) (a, 0) + distSq (a, 0) (a, b) := by
  -- The two legs, as vectors.
  let u : Vec := (a, 0)
  let w : Vec := (0, b)
  -- The legs are perpendicular: their dot product is a * 0 + 0 * b = 0.
  have hperp : dot u w = 0 := by
    show a * 0 + 0 * b = 0
    rw [Int.mul_zero, Int.zero_mul, Int.add_zero]
  -- The hypotenuse is the sum of the two leg vectors.
  have hsum : subVec (a, b) (0, 0) = addVec u w := by
    show (a - 0, b - 0) = (a + 0, 0 + b)
    rw [Int.sub_zero, Int.sub_zero, Int.add_zero, Int.zero_add]
  -- Distances are squared lengths of difference vectors, by definition.
  have key := normSq_add_of_perpendicular u w hperp
  have hhyp : distSq (0, 0) (a, b) = normSq (addVec u w) := by
    rw [distSq, hsum]
  have hleg1 : distSq (0, 0) (a, 0) = normSq u := by
    show (a - 0) * (a - 0) + (0 - 0) * (0 - 0) = a * a + 0 * 0
    rw [Int.sub_zero, Int.sub_zero]
  have hleg2 : distSq (a, 0) (a, b) = normSq w := by
    show (a - a) * (a - a) + (b - 0) * (b - 0) = 0 * 0 + b * b
    rw [Int.sub_self, Int.sub_zero]
  rw [hhyp, key, hleg1, hleg2]

/-- The classical form: the squared hypotenuse is `a ^ 2 + b ^ 2`. -/
theorem pythagoras_classic (a b : Int) :
    distSq (0, 0) (a, b) = a ^ 2 + b ^ 2 := by
  show (a - 0) * (a - 0) + (b - 0) * (b - 0) = a ^ 2 + b ^ 2
  rw [Int.sub_zero, Int.sub_zero, ← sq_eq, ← sq_eq]

/-- Sanity check on the 3-4-5 triangle: 9 + 16 = 25, by computation. -/
example : distSq (0, 0) (3, 4) = distSq (0, 0) (3, 0) + distSq (3, 0) (3, 4) := by
  decide

end Pythagoras

-- The proofs above add no axioms of their own: they depend only on
-- the standard axioms built into Lean itself (propext, Quot.sound),
-- and never on `sorryAx`, which is what an unfinished proof would show.
#print axioms Pythagoras.pythagoras
#print axioms Pythagoras.pythagoras_classic
#print axioms Pythagoras.normSq_add_of_perpendicular

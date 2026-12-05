# Hjelmslev's theorem

If the points of a line in the Euclidean plane are mapped isometrically (distance-preserving, not assumed onto) to points of another line in the same plane, then the midpoints of the segments PP′, over all points P of the first line, lie on a line. The two lines need not be distinct, and a single midpoint counts as lying on a line.

**Source:** Wikipedia, "Hjelmslev's theorem"; G. E. Martin, *The Foundations of Geometry and the Non-Euclidean Plane*, 3rd ed., p. 384.
**Status:** verified, Tier 3; proof in TuriMath/hjelmslev-theorem#3.

## What is checked

`Theorems/HjelmslevTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

The proof is elementary and is done in coordinates for statement B, then transferred to A through the equivalence. Parametrise the lines as a + tv and a′ + sv′. An isometry between them gives s = h(t) with (h(t) − h(u))²|v′|² = (t − u)²|v|². This forces h to be affine: cancel k = h(1) − h(0) ≠ 0. The midpoint of P and its image is then affine in t. If its direction vanishes, any line through that point works.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

import Mathlib

/-!
# Hjelmslev's theorem — statement A (Noether)

Source (Wikipedia, "Hjelmslev's theorem"; G. E. Martin, *The Foundations of Geometry and the
Non-Euclidean Plane*, 3rd ed., p. 384):

> if points P, Q, R... on a line are isometrically mapped to points P´, Q´, R´... of another line
> in the same plane, then the midpoints of the segments PP´, QQ´, RR´... also lie on a line.
-/

namespace TuriMath.HjelmslevTheorem.A

open Module

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Hjelmslev's theorem.

Mapping from the source quote to the Lean:
* "in the same plane": everything lives in `Plane = EuclideanSpace ℝ (Fin 2)`, the Euclidean plane.
* "a line": `ℓ₁ : AffineSubspace ℝ Plane` with `finrank ℝ ℓ₁.direction = 1`
  (this also forces `ℓ₁` nonempty, since `⊥` has direction of finrank 0).
* "another line": `ℓ₂`, likewise of direction finrank 1. "Another" is not read as "distinct":
  `ℓ₂ = ℓ₁` is allowed (per the issue notes).
* "points P, Q, R... on a line are isometrically mapped to points P´, Q´, R´...":
  `f : ℓ₁ → ℓ₂` with `Isometry f` (distances in the induced metric are preserved); `P´ = f P`.
  Surjectivity is not assumed.
* "P, Q, R...": all points `P : ℓ₁`, hence `Set.range`.
* "the midpoints of the segments PP´": `midpoint ℝ (P : Plane) (f P : Plane)`.
* "also lie on a line": `Collinear ℝ` of the set of all these midpoints. In the plane, `Collinear`
  is exactly "contained in some line" (a single point counts, per the issue notes).
-/
def Statement : Prop :=
  ∀ (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane),
    finrank ℝ ℓ₁.direction = 1 → finrank ℝ ℓ₂.direction = 1 →
    ∀ f : ℓ₁ → ℓ₂, Isometry f →
      Collinear ℝ (Set.range fun P : ℓ₁ => midpoint ℝ (P : Plane) (f P : Plane))

/-! ## Sanity section: the hypotheses can all hold at once. -/

/-- A concrete line: the `x`-axis through the origin. -/
noncomputable def xAxis : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' 0 (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

lemma finrank_xAxis : finrank ℝ xAxis.direction = 1 := by
  rw [xAxis, AffineSubspace.direction_mk']
  apply finrank_span_singleton
  intro h
  have := congrArg (fun v : Plane => v 0) h
  simp at this

/-- Two lines (here the same line twice) and an isometry between them (the identity). -/
example : ∃ (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (f : ℓ₁ → ℓ₂),
    finrank ℝ ℓ₁.direction = 1 ∧ finrank ℝ ℓ₂.direction = 1 ∧ Isometry f :=
  ⟨xAxis, xAxis, id, finrank_xAxis, finrank_xAxis, isometry_id⟩

end TuriMath.HjelmslevTheorem.A

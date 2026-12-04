import Mathlib

/-!
# Hjelmslev's theorem: statement B (Gauss, blind formalizer)

Source (issue TuriMath/hjelmslev-theorem#1, Wikipedia "Hjelmslev's theorem"; G. E. Martin,
*The Foundations of Geometry and the Non-Euclidean Plane*, p. 384):

> if points P, Q, R... on a line are isometrically mapped to points P´, Q´, R´... of another line
> in the same plane, then the midpoints of the segments PP´, QQ´, RR´... also lie on a line.

This version is deliberately elementary: the plane is `ℝ × ℝ` read as coordinates `(x, y)`,
and every geometric notion is spelled out by hand in coordinates. We do NOT use Mathlib's
`dist` on `ℝ × ℝ` (that is the sup metric, not the Euclidean one).

Mapping from the source quote to the Lean:
* "in the same plane"                    → all points live in `ℝ × ℝ` (Cartesian coordinates).
* "a line"                               → `OnLine a v`, the points `a + t • v`, `t : ℝ`, with `v ≠ 0`.
* "another line"                         → `OnLine a' v'` with `v' ≠ 0`; it may coincide with the first.
* "points P, Q, R... on a line"          → every `p` with `OnLine a v p` (all points of the line).
* "are mapped to points P´, Q´, R´..."   → a map `f`, with `p ↦ f p`; only its values on the first
                                            line matter.
* "... of another line"                  → `∀ p, OnLine a v p → OnLine a' v' (f p)`.
* "isometrically"                        → for `p, q` on the first line, the Euclidean distance
                                            between `f p` and `f q` equals that between `p` and `q`.
                                            Stated with squared distances `sqDist`: distances are
                                            `≥ 0`, so equal squares ⇔ equal distances. Not assumed onto.
* "the midpoints of the segments PP´..." → `mid p (f p)`, the coordinatewise average.
* "also lie on a line"                   → there is a line `OnLine c d` (`d ≠ 0`) containing every
                                            such midpoint. A single repeated midpoint also qualifies,
                                            since any point lies on some line.
-/

namespace TuriMath.HjelmslevTheorem.B

/-- Squared Euclidean distance between `p = (x₁, y₁)` and `q = (x₂, y₂)`:
`(x₁ - x₂)² + (y₁ - y₂)²`. -/
def sqDist (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- `p` lies on the line through `a` with direction `v`: `p = a + t • v` for some real `t`,
written out in coordinates. (Used with `v ≠ 0`, so it really is a line.) -/
def OnLine (a v p : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, p.1 = a.1 + t * v.1 ∧ p.2 = a.2 + t * v.2

/-- Midpoint of the segment `pq`, coordinatewise. -/
noncomputable def mid (p q : ℝ × ℝ) : ℝ × ℝ := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

/-- **Hjelmslev's theorem**, statement B. -/
def Statement : Prop :=
  ∀ (a v a' v' : ℝ × ℝ), v ≠ 0 → v' ≠ 0 →
    ∀ f : ℝ × ℝ → ℝ × ℝ,
      (∀ p, OnLine a v p → OnLine a' v' (f p)) →
      (∀ p q, OnLine a v p → OnLine a v q → sqDist (f p) (f q) = sqDist p q) →
      ∃ c d : ℝ × ℝ, d ≠ 0 ∧ ∀ p, OnLine a v p → OnLine c d (mid p (f p))

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- The x-axis mapped onto the y-axis by `(x, 0) ↦ (0, x)`: two distinct lines, an isometry
between them. All hypotheses of `Statement` hold together. -/
example :
    let a : ℝ × ℝ := (0, 0); let v : ℝ × ℝ := (1, 0)
    let a' : ℝ × ℝ := (0, 0); let v' : ℝ × ℝ := (0, 1)
    let f : ℝ × ℝ → ℝ × ℝ := fun p => (0, p.1)
    v ≠ 0 ∧ v' ≠ 0 ∧ (∀ p, OnLine a v p → OnLine a' v' (f p)) ∧
      (∀ p q, OnLine a v p → OnLine a v q → sqDist (f p) (f q) = sqDist p q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · rintro p ⟨t, h1, h2⟩
    exact ⟨p.1, by simp, by simp⟩
  · rintro p q ⟨s, hp1, hp2⟩ ⟨t, hq1, hq2⟩
    simp only [sqDist] at *
    simp at hp2 hq2
    simp [hp2, hq2]

/-- The same line on both sides (nothing says the lines differ), mapped by a reflection
`(x, 0) ↦ (5 - x, 0)`. All hypotheses hold. -/
example :
    let a : ℝ × ℝ := (0, 0); let v : ℝ × ℝ := (1, 0)
    let f : ℝ × ℝ → ℝ × ℝ := fun p => (5 - p.1, 0)
    v ≠ 0 ∧ (∀ p, OnLine a v p → OnLine a v (f p)) ∧
      (∀ p q, OnLine a v p → OnLine a v q → sqDist (f p) (f q) = sqDist p q) := by
  refine ⟨by simp, ?_, ?_⟩
  · rintro p ⟨t, h1, h2⟩
    exact ⟨5 - p.1, by simp, by simp⟩
  · rintro p q ⟨s, hp1, hp2⟩ ⟨t, hq1, hq2⟩
    simp at hp2 hq2
    simp only [sqDist, hp2, hq2]
    ring

/-! ## Concrete checks -/

/-- With `(x, 0) ↦ (0, x)`: `P = (2, 0) ↦ P' = (0, 2)` has midpoint `(1, 1)`. -/
example : mid ((2 : ℝ), (0 : ℝ)) ((0 : ℝ), (2 : ℝ)) = (1, 1) := by
  norm_num [mid]

/-- ... and `(1, 1)` lies on the line `y = x` (through `(0,0)` with direction `(1,1)`), `t = 1`;
`Q = (4, 0) ↦ (0, 4)` has midpoint `(2, 2)`, also on it with `t = 2`. -/
example : OnLine (0, 0) (1, 1) (mid ((2 : ℝ), (0 : ℝ)) ((0 : ℝ), (2 : ℝ))) ∧
    OnLine (0, 0) (1, 1) (mid ((4 : ℝ), (0 : ℝ)) ((0 : ℝ), (4 : ℝ))) :=
  ⟨⟨1, by norm_num [mid], by norm_num [mid]⟩, ⟨2, by norm_num [mid], by norm_num [mid]⟩⟩

/-- `OnLine` is not trivial: `(1, 0)` is not on `y = x`. -/
example : ¬ OnLine (0, 0) (1, 1) ((1 : ℝ), (0 : ℝ)) := by
  rintro ⟨t, h1, h2⟩
  simp at h1 h2
  linarith

/-- The isometry hypothesis has teeth: the stretch `(x, 0) ↦ (0, 2x)` fails it,
e.g. `sqDist (0,2) (0,0) = 4 ≠ 1 = sqDist (1,0) (0,0)`. -/
example : sqDist ((0 : ℝ), (2 : ℝ)) (0, 0) ≠ sqDist ((1 : ℝ), (0 : ℝ)) (0, 0) := by
  norm_num [sqDist]

/-- `sqDist` is the usual squared distance: `(0,0)` to `(3,4)` gives `25 = 5²`. -/
example : sqDist ((0 : ℝ), (0 : ℝ)) (3, 4) = 25 := by
  norm_num [sqDist]

end TuriMath.HjelmslevTheorem.B

import Theorems.HjelmslevTheorem.Equiv

/-!
# Hjelmslev's theorem: proof (Euler)

We prove statement B in coordinates and transfer along `equiv`. Writing points of the first line as
`a + t v`, an isometry into the second line `a' + s v'` gives `s = h t` with
`(h t - h u)² |v'|² = (t - u)² |v|²`, which forces `h` affine (`h t = h 0 + k t`). Then the midpoint of
`p(t)` and `f p(t)` is `c + t d`, affine in `t`, so it lies on a line.
-/

namespace TuriMath.HjelmslevTheorem

lemma sq_pos_of_ne_zero' {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  by_contra h
  apply hv
  have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact Prod.ext h1 h2

theorem B_statement : B.Statement := by
  intro a v a' v' hv hv' f hf hiso
  have hN := sq_pos_of_ne_zero' hv
  have hN' := sq_pos_of_ne_zero' hv'
  have H : ∀ t : ℝ, ∃ s : ℝ, (f (a.1 + t * v.1, a.2 + t * v.2)).1 = a'.1 + s * v'.1 ∧
      (f (a.1 + t * v.1, a.2 + t * v.2)).2 = a'.2 + s * v'.2 := fun t => hf _ ⟨t, rfl, rfl⟩
  choose h h1 h2 using H
  have hd : ∀ t u : ℝ, (h t - h u) ^ 2 * (v'.1 ^ 2 + v'.2 ^ 2) =
      (t - u) ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by
    intro t u
    have := hiso (a.1 + t * v.1, a.2 + t * v.2) (a.1 + u * v.1, a.2 + u * v.2)
      ⟨t, rfl, rfl⟩ ⟨u, rfl, rfl⟩
    simp only [B.sqDist, h1, h2] at this
    linear_combination this
  set k := h 1 - h 0 with hk
  have hk2 : k ^ 2 * (v'.1 ^ 2 + v'.2 ^ 2) = v.1 ^ 2 + v.2 ^ 2 := by
    have := hd 1 0; rw [hk]; linarith
  have hk0 : k ≠ 0 := by
    intro h0; rw [h0] at hk2; nlinarith
  have haff : ∀ t, h t = h 0 + k * t := by
    intro t
    set x := h t - h 0 with hx
    have e1 : x ^ 2 = t ^ 2 * k ^ 2 := by
      apply mul_right_cancel₀ hN'.ne'
      have := hd t 0
      rw [← hx] at this
      nlinarith [this, hk2]
    have e2 : (x - k) ^ 2 = (t - 1) ^ 2 * k ^ 2 := by
      apply mul_right_cancel₀ hN'.ne'
      have := hd t 1
      have hxk : h t - h 1 = x - k := by rw [hx, hk]; ring
      rw [hxk] at this
      nlinarith [this, hk2]
    have e3 : x * k = (k * t) * k := by linear_combination (-1 / 2 : ℝ) * (e2 - e1)
    have := mul_right_cancel₀ hk0 e3
    linarith
  by_cases hdz : ((v.1 + k * v'.1) / 2, (v.2 + k * v'.2) / 2) = (0, 0)
  · refine ⟨((a.1 + a'.1 + h 0 * v'.1) / 2, (a.2 + a'.2 + h 0 * v'.2) / 2), (1, 0),
      by simp, ?_⟩
    rintro p ⟨t, hp1, hp2⟩
    have hpe : p = (a.1 + t * v.1, a.2 + t * v.2) := Prod.ext hp1 hp2
    have d1 : (v.1 + k * v'.1) / 2 = 0 := congrArg Prod.fst hdz
    have d2 : (v.2 + k * v'.2) / 2 = 0 := congrArg Prod.snd hdz
    have e1 : t * v.1 + t * k * v'.1 = 0 := by linear_combination 2 * t * d1
    have e2 : t * v.2 + t * k * v'.2 = 0 := by linear_combination 2 * t * d2
    refine ⟨0, ?_, ?_⟩ <;> simp only [B.mid, hpe, h1, h2, haff t] <;> simp <;> linarith [e1, e2]
  · refine ⟨((a.1 + a'.1 + h 0 * v'.1) / 2, (a.2 + a'.2 + h 0 * v'.2) / 2),
      ((v.1 + k * v'.1) / 2, (v.2 + k * v'.2) / 2), hdz, ?_⟩
    rintro p ⟨t, hp1, hp2⟩
    have hpe : p = (a.1 + t * v.1, a.2 + t * v.2) := Prod.ext hp1 hp2
    refine ⟨t, ?_, ?_⟩ <;> simp only [B.mid, hpe, h1, h2, haff t] <;> ring

/-- **Hjelmslev's theorem.** -/
theorem main : A.Statement := equiv.mpr B_statement

end TuriMath.HjelmslevTheorem

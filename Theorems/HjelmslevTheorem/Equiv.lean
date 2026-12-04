import Theorems.HjelmslevTheorem.A
import Theorems.HjelmslevTheorem.B

/-!
# Hjelmslev's theorem: A ↔ B (Euler)

We match the two statements through the coordinate dictionary `toR`/`ofR` between
`Plane = EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. Lines of A (`finrank` of direction `1`) correspond to
lines `OnLine a v` of B, A's `Isometry` to B's `sqDist` equation, A's `midpoint` to B's `mid`,
A's `Collinear` to B's `∃ c d, d ≠ 0 ∧ …`. Neither direction uses Hjelmslev's theorem itself.
-/

namespace TuriMath.HjelmslevTheorem

open Module

/-- Coordinates of a plane point. -/
def toR (p : A.Plane) : ℝ × ℝ := (p 0, p 1)

/-- The plane point with given coordinates. -/
def ofR (q : ℝ × ℝ) : A.Plane := !₂[q.1, q.2]

@[simp] lemma toR_ofR (q : ℝ × ℝ) : toR (ofR q) = q := by simp [toR, ofR]

@[simp] lemma ofR_toR (p : A.Plane) : ofR (toR p) = p := by
  ext i; fin_cases i <;> simp [toR, ofR]

lemma ofR_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) : ofR v ≠ 0 := by
  intro h
  apply hv
  have h0 : toR (0 : A.Plane) = 0 := by simp [toR]
  have := congrArg toR h
  rwa [toR_ofR, h0] at this

lemma toR_ne_zero {v : A.Plane} (hv : v ≠ 0) : toR v ≠ 0 := by
  intro h
  apply hv
  have h0 : ofR (0 : ℝ × ℝ) = 0 := by ext i; fin_cases i <;> simp [ofR]
  have := congrArg ofR h
  rwa [ofR_toR, h0] at this

lemma dist_sq (x y : A.Plane) : dist x y ^ 2 = B.sqDist (toR x) (toR y) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [B.sqDist, toR, Real.dist_eq, sq_abs]

lemma toR_midpoint (x y : A.Plane) :
    toR (midpoint ℝ x y) = B.mid (toR x) (toR y) := by
  simp [midpoint_eq_smul_add, toR, B.mid]
  constructor <;> ring

lemma onLine_iff (P V p : A.Plane) :
    B.OnLine (toR P) (toR V) (toR p) ↔ ∃ t : ℝ, p = P + t • V := by
  constructor
  · rintro ⟨t, h1, h2⟩
    refine ⟨t, ?_⟩
    ext i; fin_cases i
    · simpa [toR] using h1
    · simpa [toR] using h2
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp [toR], by simp [toR]⟩

/-- The line through `a` with direction `v`, as an affine subspace of the plane. -/
noncomputable def lineOf (a v : ℝ × ℝ) : AffineSubspace ℝ A.Plane :=
  AffineSubspace.mk' (ofR a) (Submodule.span ℝ {ofR v})

lemma mem_lineOf (a v : ℝ × ℝ) (p : A.Plane) : p ∈ lineOf a v ↔ B.OnLine a v (toR p) := by
  have := onLine_iff (ofR a) (ofR v) p
  simp only [toR_ofR] at this
  rw [this, lineOf, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [← sub_eq_iff_eq_add'] at *; simpa [vsub_eq_sub] using ht.symm⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [vsub_eq_sub, ht]; abel⟩

lemma finrank_lineOf {a v : ℝ × ℝ} (hv : v ≠ 0) : finrank ℝ (lineOf a v).direction = 1 := by
  rw [lineOf, AffineSubspace.direction_mk']
  exact finrank_span_singleton (ofR_ne_zero hv)

lemma line_param (ℓ : AffineSubspace ℝ A.Plane) (h : finrank ℝ ℓ.direction = 1) :
    ∃ a v : A.Plane, v ≠ 0 ∧ ∀ p, p ∈ ℓ ↔ ∃ t : ℝ, p = a + t • v := by
  obtain ⟨⟨v, hvd⟩, hv0, hall⟩ := finrank_eq_one_iff'.mp h
  have hne : (ℓ : Set A.Plane).Nonempty := by
    rw [AffineSubspace.nonempty_iff_ne_bot] 
    intro hbot
    have hd : ℓ.direction = ⊥ := by rw [hbot, AffineSubspace.direction_bot]
    rw [hd, Submodule.mem_bot] at hvd
    exact hv0 (Subtype.ext hvd)
  obtain ⟨a, ha⟩ := hne
  refine ⟨a, v, fun h0 => hv0 (Subtype.ext h0), fun p => ?_⟩
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem ha p]
  constructor
  · intro hp
    obtain ⟨c, hc⟩ := hall ⟨p -ᵥ a, hp⟩
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simp only [Submodule.coe_smul, vsub_eq_sub] at this
    rw [this]; abel
  · rintro ⟨t, rfl⟩
    have : t • v ∈ ℓ.direction := ℓ.direction.smul_mem t hvd
    simpa using this

lemma collinear_iff (S : Set A.Plane) :
    Collinear ℝ S ↔ ∃ c d : ℝ × ℝ, d ≠ 0 ∧ ∀ p ∈ S, B.OnLine c d (toR p) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨p₀, v, h⟩
    by_cases hv : v = 0
    · refine ⟨toR p₀, (1, 0), by simp, fun p hp => ?_⟩
      obtain ⟨r, hr⟩ := h p hp
      subst hv
      simp at hr
      subst hr
      exact ⟨0, by simp, by simp⟩
    · refine ⟨toR p₀, toR v, toR_ne_zero hv, fun p hp => ?_⟩
      obtain ⟨r, hr⟩ := h p hp
      rw [onLine_iff]
      exact ⟨r, by rw [hr]; simp [add_comm]⟩
  · rintro ⟨c, d, hd, h⟩
    refine ⟨ofR c, ofR d, fun p hp => ?_⟩
    have := (onLine_iff (ofR c) (ofR d) p).mp (by simpa using h p hp)
    obtain ⟨t, ht⟩ := this
    exact ⟨t, by rw [ht]; simp [add_comm]⟩

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA a v a' v' hv hv' f hf hiso
    have hmem : ∀ p : lineOf a v, B.OnLine a' v' (f (toR p)) :=
      fun p => hf _ ((mem_lineOf a v p).mp p.2)
    let g : lineOf a v → lineOf a' v' := fun p =>
      ⟨ofR (f (toR p)), (mem_lineOf a' v' _).mpr (by simpa using hmem p)⟩
    have hg : Isometry g := by
      refine Isometry.of_dist_eq fun x y => ?_
      rw [Subtype.dist_eq, Subtype.dist_eq]
      have h1 := dist_sq (g x : A.Plane) (g y)
      have h2 := dist_sq (x : A.Plane) y
      have h3 := hiso (toR x) (toR y) ((mem_lineOf a v x).mp x.2) ((mem_lineOf a v y).mp y.2)
      have : B.sqDist (toR (g x : A.Plane)) (toR (g y : A.Plane)) =
          B.sqDist (f (toR x)) (f (toR y)) := by simp [g]
      rw [this, h3, ← h2] at h1
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h1
    have hcol := hA _ _ (finrank_lineOf hv) (finrank_lineOf hv') g hg
    obtain ⟨c, d, hd, hcd⟩ := (collinear_iff _).mp hcol
    refine ⟨c, d, hd, fun p hp => ?_⟩
    have hp' : ofR p ∈ lineOf a v := (mem_lineOf a v _).mpr (by simpa using hp)
    have := hcd _ ⟨⟨ofR p, hp'⟩, rfl⟩
    rw [toR_midpoint] at this
    simpa [g] using this
  · intro hB ℓ₁ ℓ₂ h1 h2 g hg
    obtain ⟨a, v, hv, hmem⟩ := line_param ℓ₁ h1
    obtain ⟨a', v', hv', hmem'⟩ := line_param ℓ₂ h2
    have key : ∀ q : ℝ × ℝ, B.OnLine (toR a) (toR v) q ↔ ofR q ∈ ℓ₁ := by
      intro q
      rw [hmem, ← onLine_iff]; simp
    have key' : ∀ q : ℝ × ℝ, B.OnLine (toR a') (toR v') q ↔ ofR q ∈ ℓ₂ := by
      intro q
      rw [hmem', ← onLine_iff]; simp
    classical
    let f : ℝ × ℝ → ℝ × ℝ := fun q =>
      if h : ofR q ∈ ℓ₁ then toR (g ⟨ofR q, h⟩ : A.Plane) else 0
    have hf : ∀ (q : ℝ × ℝ) (h : ofR q ∈ ℓ₁), f q = toR (g ⟨ofR q, h⟩ : A.Plane) := by
      intro q h; simp [f, h]
    obtain ⟨c, d, hd, hcd⟩ := hB (toR a) (toR v) (toR a') (toR v') (toR_ne_zero hv)
      (toR_ne_zero hv') f
      (by
        intro q hq
        have hq' := (key q).mp hq
        rw [hf q hq', key']
        simpa using (g ⟨ofR q, hq'⟩).2)
      (by
        intro p q hp hq
        have hp' := (key p).mp hp
        have hq' := (key q).mp hq
        rw [hf p hp', hf q hq']
        have h1 := dist_sq (g ⟨ofR p, hp'⟩ : A.Plane) (g ⟨ofR q, hq'⟩)
        have h4 := hg.dist_eq ⟨ofR p, hp'⟩ ⟨ofR q, hq'⟩
        rw [Subtype.dist_eq, Subtype.dist_eq] at h4
        rw [h4] at h1
        have h2 := dist_sq (ofR p) (ofR q)
        simp only [toR_ofR] at h2
        rw [h2] at h1
        exact h1.symm)
    rw [collinear_iff]
    refine ⟨c, d, hd, ?_⟩
    rintro _ ⟨P, rfl⟩
    have hP : B.OnLine (toR a) (toR v) (toR (P : A.Plane)) := (key _).mpr (by simpa using P.2)
    have := hcd _ hP
    have e : f (toR (P : A.Plane)) = toR (g P : A.Plane) := by
      rw [hf _ (by simpa using P.2)]
      simp
    rw [e, ← toR_midpoint] at this
    exact this

end TuriMath.HjelmslevTheorem

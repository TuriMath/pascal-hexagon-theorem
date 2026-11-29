import Mathlib

/-!
# Pascal's hexagon theorem: statement A (Noether)

Setting: the real projective plane `ℙ ℝ (Fin 3 → ℝ)` (lines through the origin in `ℝ³`),
as the source's second sentence asks ("the most natural setting … is in a projective plane").
-/

namespace TuriMath.PascalHexagon.A

open Projectivization

/-- The real projective plane: lines through the origin in `ℝ³`. -/
abbrev Plane := Projectivization ℝ (Fin 3 → ℝ)

/-- A point of the plane lies on the conic `Q = 0`. `Q` is homogeneous, so testing one
representative vector is the same as testing all of them. -/
def OnConic (Q : QuadraticForm ℝ (Fin 3 → ℝ)) (P : Plane) : Prop := Q (Projectivization.rep P) = 0

/-- The line through two points (the span of `{P, R}`; a genuine line when `P ≠ R`). -/
noncomputable def line (P R : Plane) : Projectivization.Subspace ℝ (Fin 3 → ℝ) :=
  Projectivization.Subspace.span {P, R}

/-- **Pascal's theorem.** Source → Lean, one line each:

* "in a projective plane" → points live in `Plane = ℙ ℝ (Fin 3 → ℝ)` (`Projectivization`).
* "a conic" → the zero set `OnConic Q` of a quadratic form `Q` on `ℝ³`;
  non-degenerate (issue notes) → `(QuadraticMap.associated Q).Nondegenerate`.
* "six arbitrary points" → `A B C D E F : Plane`, pairwise distinct (issue notes): 15 `≠` facts.
* "chosen on a conic" → `OnConic Q` for each of the six.
* "joined … to form a hexagon" (order A,B,C,D,E,F) → sides `line A B`, `line B C`, `line C D`,
  `line D E`, `line E F`, `line F A`.
* "three pairs of opposite sides" → (AB, DE), (BC, EF), (CD, FA).
* "meet at three points" → there exist `X ∈ AB ∩ DE`, `Y ∈ BC ∩ EF`, `Z ∈ CD ∩ FA`.
* "which lie on a straight line" → every such choice of `X, Y, Z` is collinear
  (Mathlib's `Projectivization.IsCollinear`). Stated for *every* choice, so the conclusion cannot be
  satisfied by picking convenient points if two opposite sides ever coincided.
-/
def Statement : Prop :=
  ∀ (Q : QuadraticForm ℝ (Fin 3 → ℝ)), (QuadraticMap.associated Q).Nondegenerate →
  ∀ (A B C D E F : Plane),
    A ≠ B → A ≠ C → A ≠ D → A ≠ E → A ≠ F →
    B ≠ C → B ≠ D → B ≠ E → B ≠ F →
    C ≠ D → C ≠ E → C ≠ F →
    D ≠ E → D ≠ F →
    E ≠ F →
    OnConic Q A → OnConic Q B → OnConic Q C → OnConic Q D → OnConic Q E → OnConic Q F →
    (∃ X Y Z : Plane,
        X ∈ line A B ∧ X ∈ line D E ∧
        Y ∈ line B C ∧ Y ∈ line E F ∧
        Z ∈ line C D ∧ Z ∈ line F A) ∧
    (∀ X Y Z : Plane,
        X ∈ line A B → X ∈ line D E →
        Y ∈ line B C → Y ∈ line E F →
        Z ∈ line C D → Z ∈ line F A →
        IsCollinear ({X, Y, Z} : Set Plane))

/-! ## Sanity section

The hypotheses can all hold at once: the form `x² + y² - z²` is nondegenerate, and the six points
`(1 - t², 2t, 1 + t²)` for `t = 0, 1, 2, 3, 4, 5` are pairwise distinct points on its conic. -/

/-- The matrix `diag(1, 1, -1)`. -/
def M₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]

/-- The form `x² + y² - z²`. -/
noncomputable def Q₀ : QuadraticForm ℝ (Fin 3 → ℝ) := (Matrix.toBilin' M₀).toQuadraticMap

lemma Q₀_apply (v : Fin 3 → ℝ) : Q₀ v = v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 := by
  simp [Q₀, M₀, Matrix.toBilin'_apply', dotProduct, Fin.sum_univ_three,
    Matrix.mulVec, Matrix.diagonal]
  ring

lemma Q₀_nondegenerate : (QuadraticMap.associated Q₀).Nondegenerate := by
  have hsymm : ∀ x y, Matrix.toBilin' M₀ x y = Matrix.toBilin' M₀ y x := by
    intro x y
    simp [M₀, Matrix.toBilin'_apply', Matrix.diagonal, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three]
    ring
  have h : QuadraticMap.associated Q₀ = Matrix.toBilin' M₀ :=
    QuadraticMap.associated_left_inverse ℝ hsymm
  rw [h]
  apply LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero'
  simp [M₀, Matrix.det_diagonal, Fin.prod_univ_three]

/-- The point `(1 - t², 2t, 1 + t²)`. -/
def v₀ (t : ℝ) : Fin 3 → ℝ := ![1 - t ^ 2, 2 * t, 1 + t ^ 2]

lemma v₀_ne_zero (t : ℝ) : v₀ t ≠ 0 := by
  intro h
  have := congrFun h 2
  simp [v₀] at this
  nlinarith [sq_nonneg t]

/-- The projective point `[1 - t² : 2t : 1 + t²]`. -/
noncomputable def p₀ (t : ℝ) : Plane := mk ℝ (v₀ t) (v₀_ne_zero t)

lemma p₀_onConic (t : ℝ) : OnConic Q₀ (p₀ t) := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℝ (v₀ t) (v₀_ne_zero t)
  unfold OnConic p₀
  rw [← ha, Units.smul_def, QuadraticMap.map_smul, Q₀_apply]
  simp [v₀]
  ring

lemma p₀_ne {s t : ℝ} (hst : s ≠ t) : p₀ s ≠ p₀ t := by
  intro h
  rw [p₀, p₀, mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have h2 := congrFun ha 2
  simp [v₀] at h0 h1 h2
  -- a(1+t²) = 1+s², a(1-t²) = 1-s²  ⇒  a = 1 and s² = t²;  a·2t = 2s ⇒ s = t.
  have ha1 : a = 1 := by nlinarith
  subst ha1
  apply hst
  linarith

/-- All hypotheses of `Statement` hold together. -/
example : ∃ (Q : QuadraticForm ℝ (Fin 3 → ℝ)), (QuadraticMap.associated Q).Nondegenerate ∧
    ∃ (A B C D E F : Plane),
      A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ A ≠ E ∧ A ≠ F ∧
      B ≠ C ∧ B ≠ D ∧ B ≠ E ∧ B ≠ F ∧
      C ≠ D ∧ C ≠ E ∧ C ≠ F ∧
      D ≠ E ∧ D ≠ F ∧
      E ≠ F ∧
      OnConic Q A ∧ OnConic Q B ∧ OnConic Q C ∧ OnConic Q D ∧ OnConic Q E ∧ OnConic Q F :=
  ⟨Q₀, Q₀_nondegenerate, p₀ 0, p₀ 1, p₀ 2, p₀ 3, p₀ 4, p₀ 5,
    p₀_ne (by norm_num), p₀_ne (by norm_num), p₀_ne (by norm_num), p₀_ne (by norm_num),
    p₀_ne (by norm_num), p₀_ne (by norm_num), p₀_ne (by norm_num), p₀_ne (by norm_num),
    p₀_ne (by norm_num), p₀_ne (by norm_num), p₀_ne (by norm_num), p₀_ne (by norm_num),
    p₀_ne (by norm_num), p₀_ne (by norm_num), p₀_ne (by norm_num),
    p₀_onConic 0, p₀_onConic 1, p₀_onConic 2, p₀_onConic 3, p₀_onConic 4, p₀_onConic 5⟩

end TuriMath.PascalHexagon.A

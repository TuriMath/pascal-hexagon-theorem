import Mathlib

/-!
# Pascal's hexagon theorem: statement B (Gauss)

Elementary, coordinate phrasing in homogeneous coordinates. A point of the real projective
plane is a nonzero vector of `ℝ³` (`Fin 3 → ℝ`), up to nonzero scaling. Everything is said
with 3×3 determinants and a symmetric matrix; no `Projectivization`, no subspaces.

## Source quote → Lean, one line each
* "projective plane" / "most natural setting … a projective plane": points are nonzero
  `v : Fin 3 → ℝ`, and `v`, `c • v` are the same point; two points are distinct iff neither
  is a scalar multiple of the other (`∀ c, p i ≠ c • p j`).
* "a conic" (non-degenerate, per the issue notes): a symmetric matrix `M` with `M.det ≠ 0`,
  i.e. a nondegenerate quadratic form `v ↦ dotProduct v (M.mulVec v)` on `ℝ³`.
* "six arbitrary points are chosen on a conic": `p : Fin 6 → Fin 3 → ℝ`, each `p i ≠ 0`,
  `dotProduct (p i) (M.mulVec (p i)) = 0`, pairwise distinct as projective points.
* "joined … to form a hexagon": A, B, C, D, E, F = `p 0, …, p 5`; sides AB, BC, CD, DE, EF, FA.
* "the line through P and Q" (P ≠ Q): point `X` lies on it iff `(Matrix.of ![P, Q, X]).det = 0`
  (`OnLine P Q X`).
* "three pairs of opposite sides": (AB, DE), (BC, EF), (CD, FA).
* "(extended if necessary) meet at three points": there exist nonzero `X, Y, Z` with
  `X ∈ AB ∩ DE`, `Y ∈ BC ∩ EF`, `Z ∈ CD ∩ FA`.
* "which lie on a straight line": for *every* such choice of `X, Y, Z`,
  `(Matrix.of ![X, Y, Z]).det = 0` (three nonzero vectors of `ℝ³` are dependent iff the points are
  collinear).
-/

namespace TuriMath.PascalHexagon.B

/-- `X` lies on the projective line through the points `P` and `Q` (homogeneous coordinates):
the three vectors are linearly dependent. -/
def OnLine (P Q X : Fin 3 → ℝ) : Prop :=
  (Matrix.of ![P, Q, X]).det = 0

/-- Three points of the projective plane are collinear. -/
def Collinear3 (X Y Z : Fin 3 → ℝ) : Prop :=
  (Matrix.of ![X, Y, Z]).det = 0

/-- **Pascal's theorem.** Six pairwise distinct points `p 0, …, p 5` (= A, …, F) on the
nondegenerate conic `dotProduct v (M.mulVec v) = 0` in the real projective plane. The opposite sides
AB & DE, BC & EF, CD & FA meet, and any three such meeting points are collinear. -/
def Statement : Prop :=
  ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 6 → Fin 3 → ℝ),
    M.IsSymm → M.det ≠ 0 →
    (∀ i, p i ≠ 0) →
    (∀ i, dotProduct (p i) (M.mulVec (p i)) = 0) →
    (∀ i j, i ≠ j → ∀ c : ℝ, p i ≠ c • p j) →
    (∃ X Y Z : Fin 3 → ℝ, X ≠ 0 ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
        OnLine (p 0) (p 1) X ∧ OnLine (p 3) (p 4) X ∧
        OnLine (p 1) (p 2) Y ∧ OnLine (p 4) (p 5) Y ∧
        OnLine (p 2) (p 3) Z ∧ OnLine (p 5) (p 0) Z) ∧
    (∀ X Y Z : Fin 3 → ℝ, X ≠ 0 → Y ≠ 0 → Z ≠ 0 →
        OnLine (p 0) (p 1) X → OnLine (p 3) (p 4) X →
        OnLine (p 1) (p 2) Y → OnLine (p 4) (p 5) Y →
        OnLine (p 2) (p 3) Z → OnLine (p 5) (p 0) Z →
        Collinear3 X Y Z)

/-! ## Sanity section

The conic `x² + y² - z² = 0` (the unit circle) and the six points
A = (1,0,1), B = (0,1,1), C = (-1,0,1), D = (0,-1,1), E = (3/5,4/5,1), F = (-3/5,4/5,1)
satisfy every hypothesis at once. -/

/-- The circle `x² + y² = z²`. -/
def circleM : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, -1]

/-- Six points on it. -/
noncomputable def hex : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 1], ![0, 1, 1], ![-1, 0, 1], ![0, -1, 1], ![3/5, 4/5, 1], ![-3/5, 4/5, 1]]

example : circleM.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

example : circleM.det ≠ 0 := by
  simp [circleM, Matrix.det_fin_three]

example : ∀ i, hex i ≠ 0 := by
  intro i h
  have := congrFun h 2
  fin_cases i <;> simp [hex] at this

example : ∀ i, dotProduct (hex i) (circleM.mulVec (hex i)) = 0 := by
  intro i
  fin_cases i <;>
    simp [hex, circleM, dotProduct, Fin.sum_univ_three, Matrix.mulVec] <;> norm_num

example : ∀ i j, i ≠ j → ∀ c : ℝ, hex i ≠ c • hex j := by
  intro i j hij c h
  -- every third coordinate is 1, so c = 1, so hex i = hex j
  have h2 := congrFun h 2
  have hc : c = 1 := by
    fin_cases i <;> fin_cases j <;> simp [hex] at h2 <;> linarith
  subst hc
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;> simp [hex] at h0 h1 hij <;> linarith

/-! ## Concrete checks

For this hexagon: AB ∩ DE = (1,1,2), BC ∩ EF = (1,-4,-5), CD ∩ FA = (-3,2,1)
(computed by hand with cross products), and det of those three is 0: Pascal holds here. -/

example :
    OnLine (hex 0) (hex 1) ![1, 1, 2] ∧ OnLine (hex 3) (hex 4) ![1, 1, 2] ∧
    OnLine (hex 1) (hex 2) ![1, -4, -5] ∧ OnLine (hex 4) (hex 5) ![1, -4, -5] ∧
    OnLine (hex 2) (hex 3) ![-3, 2, 1] ∧ OnLine (hex 5) (hex 0) ![-3, 2, 1] ∧
    Collinear3 ![1, 1, 2] ![1, -4, -5] ![-3, 2, 1] := by
  simp [OnLine, Collinear3, hex, Matrix.det_fin_three]
  norm_num

/-- `OnLine` is not trivial: (1,0,0) is not on the line through (0,1,0) and (0,0,1). -/
example : ¬ OnLine ![0, 1, 0] ![0, 0, 1] ![1, 0, 0] := by
  simp [OnLine, Matrix.det_fin_three]

/-- `Collinear3` is not trivial: the three coordinate points are not collinear. -/
example : ¬ Collinear3 ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] := by
  simp [Collinear3, Matrix.det_fin_three]

/-- Three points on one line are collinear: (1,0,1), (0,1,1), (2,-1,1) lie on x + y = z. -/
example : Collinear3 ![1, 0, 1] ![0, 1, 1] ![2, -1, 1] := by
  simp [Collinear3, Matrix.det_fin_three]; norm_num

end TuriMath.PascalHexagon.B

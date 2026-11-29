import Theorems.PascalHexagon.Equiv

/-! # Pascal's hexagon theorem: proof (Euler)

Coordinate proof of statement B, transported to A by `equiv`. Key identity: `det[(AB×DE),(BC×EF),(CD×FA)] = -det(Veronese 6×6)`, which vanishes on a conic. -/

open Matrix

namespace TuriMath.PascalHexagon

def V (p : Fin 3 → ℝ) : Fin 6 → ℝ := ![p 0^2, p 1^2, p 2^2, p 0*p 1, p 1*p 2, p 2*p 0]

set_option maxHeartbeats 0 in
theorem ident (A B C D E F : Fin 3 → ℝ) :
    (Matrix.of ![crossProduct (crossProduct A B) (crossProduct D E),
      crossProduct (crossProduct B C) (crossProduct E F),
      crossProduct (crossProduct C D) (crossProduct F A)]).det
      = - (Matrix.of ![V A, V B, V C, V D, V E, V F]).det := by
  simp (config := {maxSteps := 100000000}) only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succAbove_zero]
  simp (config := {maxSteps := 100000000}) [V, crossProduct, Fin.succAbove, Fin.lt_def]
  ring

lemma det_eq (u v w : Fin 3 → ℝ) :
    (Matrix.of ![u, v, w]).det = crossProduct u v ⬝ᵥ w := by
  simp [Matrix.det_fin_three, dotProduct, Fin.sum_univ_three, cross_apply]
  ring

lemma sym_dot {M : Matrix (Fin 3) (Fin 3) ℝ} (hs : M.IsSymm) (u v : Fin 3 → ℝ) :
    u ⬝ᵥ M.mulVec v = v ⬝ᵥ M.mulVec u := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs.eq, dotProduct_comm]

lemma iso_pair_false {M : Matrix (Fin 3) (Fin 3) ℝ} (hs : M.IsSymm) (hd : M.det ≠ 0)
    {A B : Fin 3 → ℝ} (hAB : crossProduct A B ≠ 0)
    (h1 : A ⬝ᵥ M.mulVec A = 0) (h2 : A ⬝ᵥ M.mulVec B = 0) (h3 : B ⬝ᵥ M.mulVec B = 0) : False := by
  set R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![A, B, crossProduct A B] with hR
  have hRd : R.det ≠ 0 := by
    rw [hR, det_eq]
    intro h
    exact hAB (dotProduct_self_eq_zero.1 h)
  have hG : (R * M * Rᵀ).det = R.det * M.det * R.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have h21 : B ⬝ᵥ M.mulVec A = 0 := by rw [sym_dot hs, h2]
  have hz : (R * M * Rᵀ).det = 0 := by
    have e : ∀ i j, (R * M * Rᵀ) i j = (R i) ⬝ᵥ M.mulVec (R j) := by
      intro i j
      simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.transpose_apply]
      ring
    rw [Matrix.det_fin_three, e, e, e, e, e, e, e, e, e]
    have a0 : R 0 = A := rfl
    have a1 : R 1 = B := rfl
    rw [a0, a1, h1, h2, h21, h3]
    ring
  rw [hG] at hz
  exact (mul_ne_zero (mul_ne_zero hRd hd) hRd) hz


lemma indep_of_nonprop {A B : Fin 3 → ℝ} (hB : B ≠ 0) (h : ∀ c : ℝ, A ≠ c • B) :
    LinearIndependent ℝ ![A, B] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases hs : s = 0
  · subst hs
    simp only [zero_smul, zero_add, smul_eq_zero] at hst
    rcases hst with h0 | h0
    · exact ⟨rfl, h0⟩
    · exact absurd h0 hB
  · exfalso
    apply h (-(t / s))
    ext i
    have := congrFun hst i
    simp at this ⊢
    field_simp
    linarith

lemma no_three {M : Matrix (Fin 3) (Fin 3) ℝ} (hs : M.IsSymm) (hd : M.det ≠ 0)
    {A B C : Fin 3 → ℝ} (hB0 : B ≠ 0) (hAB : ∀ c : ℝ, A ≠ c • B)
    (hCA : ∀ c : ℝ, C ≠ c • A) (hCB : ∀ c : ℝ, C ≠ c • B)
    (hA : A ⬝ᵥ M.mulVec A = 0) (hB : B ⬝ᵥ M.mulVec B = 0) (hC : C ⬝ᵥ M.mulVec C = 0)
    (hdet : (Matrix.of ![A, B, C]).det = 0) : False := by
  have hli := indep_of_nonprop hB0 hAB
  have hcr : crossProduct A B ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.2 hli
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 ((mem_span_iff_det hli).2 hdet)
  have hab : A ⬝ᵥ M.mulVec B ≠ 0 := fun h => iso_pair_false hs hd hcr hA h hB
  have hBA := sym_dot hs B A
  have h2 : (a • A + b • B) ⬝ᵥ M.mulVec (a • A + b • B) = 2 * a * b * (A ⬝ᵥ M.mulVec B) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hA, hB, hBA]
    ring
  rw [hC] at h2
  have : a * b = 0 := by
    have h3 : 2 * (a * b) * (A ⬝ᵥ M.mulVec B) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact absurd h hab
  rcases mul_eq_zero.1 this with h | h
  · exact hCB b (by simp [h])
  · exact hCA a (by simp [h])

lemma cross_dot_self' (R S : Fin 3 → ℝ) : crossProduct R S ⬝ᵥ R = 0 := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring

lemma lines_ne {M : Matrix (Fin 3) (Fin 3) ℝ} (hs : M.IsSymm) (hd : M.det ≠ 0)
    {P Q R S : Fin 3 → ℝ} (hQ0 : Q ≠ 0) (hS0 : S ≠ 0) (hPQ : ∀ c : ℝ, P ≠ c • Q)
    (hRS : ∀ c : ℝ, R ≠ c • S) (hRP : ∀ c : ℝ, R ≠ c • P) (hRQ : ∀ c : ℝ, R ≠ c • Q)
    (hP : P ⬝ᵥ M.mulVec P = 0) (hQ : Q ⬝ᵥ M.mulVec Q = 0) (hR : R ⬝ᵥ M.mulVec R = 0) :
    crossProduct (crossProduct P Q) (crossProduct R S) ≠ 0 := by
  intro h0
  have hu : crossProduct P Q ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.2 (indep_of_nonprop hQ0 hPQ)
  have hv : crossProduct R S ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.2 (indep_of_nonprop hS0 hRS)
  have hnl : ¬ LinearIndependent ℝ ![crossProduct P Q, crossProduct R S] :=
    fun hl => (crossProduct_ne_zero_iff_linearIndependent.2 hl) h0
  rw [LinearIndependent.pair_iff] at hnl
  push Not at hnl
  obtain ⟨s, t, hst, hne⟩ := hnl
  have hs0 : s ≠ 0 := by
    intro h
    subst h
    have ht := hne rfl
    simp only [zero_smul, zero_add, smul_eq_zero] at hst
    rcases hst with h | h
    · exact ht h
    · exact hv h
  have h2 : crossProduct P Q ⬝ᵥ R = 0 := by
    have := congrArg (fun w => w ⬝ᵥ R) hst
    simp [add_dotProduct, smul_dotProduct, cross_dot_self'] at this
    rcases this with h | h
    · exact absurd h hs0
    · exact h
  exact no_three hs hd hQ0 hPQ hRP hRQ hP hQ hR ((det_eq _ _ _).trans h2)

lemma meet {u v X : Fin 3 → ℝ} (huv : crossProduct u v ≠ 0) (hu : u ⬝ᵥ X = 0) (hv : v ⬝ᵥ X = 0) :
    ∃ l : ℝ, X = l • crossProduct u v := by
  have bac : crossProduct X (crossProduct u v) = (X ⬝ᵥ v) • u - (X ⬝ᵥ u) • v := by
    ext i
    fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  have h1 : crossProduct X (crossProduct u v) = 0 := by
    rw [bac, dotProduct_comm X v, dotProduct_comm X u, hu, hv]; simp
  have hnl : ¬ LinearIndependent ℝ ![X, crossProduct u v] :=
    fun hl => (crossProduct_ne_zero_iff_linearIndependent.2 hl) h1
  rw [LinearIndependent.pair_iff] at hnl
  push Not at hnl
  obtain ⟨s, t, hst, hne⟩ := hnl
  have hs0 : s ≠ 0 := by
    intro h
    subst h
    have ht := hne rfl
    simp only [zero_smul, zero_add, smul_eq_zero] at hst
    rcases hst with h | h
    · exact ht h
    · exact huv h
  refine ⟨-(t / s), ?_⟩
  ext i
  have := congrFun hst i
  simp at this ⊢
  field_simp
  linarith


/-- Coefficient vector of the quadratic form `v ↦ v ⬝ M v` on the monomials of `V`. -/
def qv (M : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  ![M 0 0, M 1 1, M 2 2, 2 * M 0 1, 2 * M 1 2, 2 * M 2 0]

lemma V_dot {M : Matrix (Fin 3) (Fin 3) ℝ} (hs : M.IsSymm) (v : Fin 3 → ℝ) :
    V v ⬝ᵥ qv M = v ⬝ᵥ M.mulVec v := by
  have h10 := hs.apply 0 1
  have h21 := hs.apply 1 2
  have h02 := hs.apply 2 0
  simp [V, qv, dotProduct, Matrix.mulVec, Fin.sum_univ_six, Fin.sum_univ_three]
  rw [h10, h21, h02]
  ring

lemma det6_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (hs : M.IsSymm) (hd : M.det ≠ 0)
    (p : Fin 6 → Fin 3 → ℝ) (hconic : ∀ i, p i ⬝ᵥ M.mulVec (p i) = 0) :
    (Matrix.of ![V (p 0), V (p 1), V (p 2), V (p 3), V (p 4), V (p 5)]).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨qv M, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    have h5 := congrFun h 5
    simp [qv] at h0 h1 h2 h3 h4 h5
    apply hd
    have : M = 0 := by
      have a := hs.apply 0 1
      have b := hs.apply 1 2
      have c := hs.apply 2 0
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    rw [this]; simp
  · ext i
    have key : ∀ i, (Matrix.of ![V (p 0), V (p 1), V (p 2), V (p 3), V (p 4), V (p 5)]).mulVec (qv M) i
        = V (p i) ⬝ᵥ qv M := by
      intro i
      fin_cases i <;> rfl
    rw [key, V_dot hs]
    exact hconic i


lemma onLine_iff (P Q X : Fin 3 → ℝ) : B.OnLine P Q X ↔ crossProduct P Q ⬝ᵥ X = 0 := by
  unfold B.OnLine; rw [det_eq]

lemma cross_self_dot (u v : Fin 3 → ℝ) : u ⬝ᵥ crossProduct u v = 0 := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring

lemma cross_dot_self2 (u v : Fin 3 → ℝ) : v ⬝ᵥ crossProduct u v = 0 := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring

/-- Pascal's theorem in coordinates (statement B). -/
theorem b_statement : B.Statement := by
  intro M p hs hd hp0 hconic hdist
  have hdet6 := det6_zero hs hd p hconic
  have ne : ∀ i j, i ≠ j → ∀ c : ℝ, p i ≠ c • p j := hdist
  -- the three canonical meeting points
  have hX := lines_ne hs hd (hp0 1) (hp0 4) (ne 0 1 (by decide)) (ne 3 4 (by decide))
    (ne 3 0 (by decide)) (ne 3 1 (by decide)) (hconic 0) (hconic 1) (hconic 3)
  have hY := lines_ne hs hd (hp0 2) (hp0 5) (ne 1 2 (by decide)) (ne 4 5 (by decide))
    (ne 4 1 (by decide)) (ne 4 2 (by decide)) (hconic 1) (hconic 2) (hconic 4)
  have hZ := lines_ne hs hd (hp0 3) (hp0 0) (ne 2 3 (by decide)) (ne 5 0 (by decide))
    (ne 5 2 (by decide)) (ne 5 3 (by decide)) (hconic 2) (hconic 3) (hconic 5)
  refine ⟨⟨crossProduct (crossProduct (p 0) (p 1)) (crossProduct (p 3) (p 4)),
      crossProduct (crossProduct (p 1) (p 2)) (crossProduct (p 4) (p 5)),
      crossProduct (crossProduct (p 2) (p 3)) (crossProduct (p 5) (p 0)),
      hX, hY, hZ, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [onLine_iff, cross_self_dot]
  · rw [onLine_iff, cross_dot_self2]
  · rw [onLine_iff, cross_self_dot]
  · rw [onLine_iff, cross_dot_self2]
  · rw [onLine_iff, cross_self_dot]
  · rw [onLine_iff, cross_dot_self2]
  · intro X Y Z _ _ _ hX1 hX2 hY1 hY2 hZ1 hZ2
    rw [onLine_iff] at hX1 hX2 hY1 hY2 hZ1 hZ2
    obtain ⟨l, rfl⟩ := meet hX hX1 hX2
    obtain ⟨m, rfl⟩ := meet hY hY1 hY2
    obtain ⟨n, rfl⟩ := meet hZ hZ1 hZ2
    unfold B.Collinear3
    have h := ident (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)
    rw [hdet6, neg_zero] at h
    simp only [Matrix.det_fin_three, Matrix.det_fin_three] at h ⊢
    simp at h ⊢
    linear_combination (l * m * n) * h

/-- **Pascal's hexagon theorem** (statement A), via the proved equivalence with B. -/
theorem main : A.Statement := equiv.2 b_statement

end TuriMath.PascalHexagon

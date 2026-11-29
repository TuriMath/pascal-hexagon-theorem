import Theorems.PascalHexagon.A
import Theorems.PascalHexagon.B

/-!
# Pascal's hexagon theorem: A ↔ B (Euler)

Dictionary between the two statements (A: `Projectivization`, quadratic form `Q`, projective
subspaces; B: nonzero vectors, symmetric matrix `M`, determinants):

* conic: `Q v = v ⬝ M v` (`M` = Gram matrix of `associated Q`, resp. `Q = toBilin' M`);
  nondegenerate `associated Q` ↔ `M.det ≠ 0`.
* point: `mk (p i)` ↔ `rep (P i)`; distinct points ↔ no scalar relation.
* side: `X ∈ line P R` ↔ `det ![P, R, X] = 0` (for `P ≠ R`) (`mem_line_iff`).
* collinear: `IsCollinear {X, Y, Z}` ↔ `det ![X, Y, Z] = 0` (`collinear_iff`).

Neither direction proves Pascal's theorem: each direction takes the other statement as hypothesis.
-/

open Projectivization

namespace TuriMath.PascalHexagon
open A
open Projectivization (rep)

lemma mem_span_pair_iff {v w x : Fin 3 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) (hx : x ≠ 0) :
    mk ℝ x hx ∈ line (mk ℝ v hv) (mk ℝ w hw) ↔ x ∈ Submodule.span ℝ {v, w} := by
  unfold line
  constructor
  · intro h
    have : Projectivization.Subspace.span {mk ℝ v hv, mk ℝ w hw} ≤ (Submodule.span ℝ {v, w}).projectivization := by
      rw [Projectivization.Subspace.span_le_subspace_iff]
      intro u hu
      rcases hu with rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    exact this h
  · intro h
    rw [Projectivization.Subspace.mem_span]
    intro W hW
    rw [← Projectivization.Subspace.mem_submodule_iff _ hx]
    have : Submodule.span ℝ {v, w} ≤ Projectivization.Subspace.submodule W := by
      rw [Submodule.span_le]
      intro u hu
      rcases hu with rfl | rfl
      · rw [SetLike.mem_coe, Projectivization.Subspace.mem_submodule_iff _ hv]
        exact hW (by simp)
      · rw [SetLike.mem_coe, Projectivization.Subspace.mem_submodule_iff _ hw]
        exact hW (by simp)
    exact this h

lemma indep_of_ne {v w : Fin 3 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) (h : mk ℝ v hv ≠ mk ℝ w hw) :
    LinearIndependent ℝ ![v, w] := by
  rw [← independent_mk_iff_LinearIndependent hv hw, independent_pair_iff_ne]; exact h

lemma mem_span_iff_det {v w x : Fin 3 → ℝ} (hvw : LinearIndependent ℝ ![v, w]) :
    x ∈ Submodule.span ℝ {v, w} ↔ (Matrix.of ![v, w, x]).det = 0 := by
  constructor
  · intro h
    rw [Submodule.mem_span_pair] at h
    obtain ⟨a, b, rfl⟩ := h
    simp [Matrix.det_fin_three]
    ring
  · intro h
    obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    have h2 : c 2 ≠ 0 := by
      intro h2
      have : c 0 • v + c 1 • w = 0 := by
        ext i
        have := congrFun hc0 i
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, h2] at this
        simp [this]
      have := LinearIndependent.pair_iff.1 hvw (c 0) (c 1) this
      apply hc
      ext i; fin_cases i <;> simp [this.1, this.2, h2]
    rw [Submodule.mem_span_pair]
    refine ⟨-(c 0 / c 2), -(c 1 / c 2), ?_⟩
    ext i
    have := congrFun hc0 i
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at this ⊢
    field_simp
    linarith

lemma mem_line_iff {v w x : Fin 3 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) (hx : x ≠ 0)
    (h : mk ℝ v hv ≠ mk ℝ w hw) :
    mk ℝ x hx ∈ line (mk ℝ v hv) (mk ℝ w hw) ↔ (Matrix.of ![v, w, x]).det = 0 := by
  rw [mem_span_pair_iff, mem_span_iff_det (indep_of_ne hv hw h)]

lemma collinear_iff {x y z : Fin 3 → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    IsCollinear ({mk ℝ x hx, mk ℝ y hy, mk ℝ z hz} : Set Plane) ↔ (Matrix.of ![x, y, z]).det = 0 := by
  have key : LinearIndependent ℝ ![x, y, z] ↔ (Matrix.of ![x, y, z]).det ≠ 0 := by
    have := Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of ![x, y, z])
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at this
    exact this
  constructor
  · rintro ⟨M, hfin, hrk, hsub⟩
    by_contra hdet
    have hli := key.2 hdet
    have hmem : ∀ u : Fin 3 → ℝ, (hu : u ≠ 0) → mk ℝ u hu ∈ M → u ∈ M.submodule :=
      fun u hu h => (Projectivization.Subspace.mem_submodule_iff _ hu).2 h
    have hle : Submodule.span ℝ (Set.range ![x, y, z]) ≤ M.submodule := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hmem x hx (hsub (by simp))
      · exact hmem y hy (hsub (by simp))
      · exact hmem z hz (hsub (by simp))
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli] at h1
    simp at h1
    omega
  · intro h
    have hnli : ¬ LinearIndependent ℝ ![x, y, z] := fun hl => (key.1 hl) h
    set W := Submodule.span ℝ (Set.range ![x, y, z]) with hW
    have hsm : Projectivization.Subspace.submodule W.projectivization = W :=
      OrderIso.apply_symm_apply _ _
    have hlt : Module.finrank ℝ W < 3 := by
      have h1 : Module.finrank ℝ W ≤ 3 := by
        have := finrank_range_le_card (R := ℝ) (b := ![x, y, z])
        simpa [hW, Set.finrank] using this
      refine lt_of_le_of_ne h1 fun h3 => hnli ?_
      rw [linearIndependent_iff_card_eq_finrank_span]
      simpa [hW, Set.finrank] using h3.symm
    refine ⟨W.projectivization, ?_, ?_, ?_⟩
    · rw [hsm]; infer_instance
    · rw [hsm]; omega
    · intro u hu
      rcases hu with rfl | rfl | rfl
      · exact (Submodule.mk_mem_projectivization_iff _ _).2 (Submodule.subset_span ⟨0, rfl⟩)
      · exact (Submodule.mk_mem_projectivization_iff _ _).2 (Submodule.subset_span ⟨1, rfl⟩)
      · exact (Submodule.mk_mem_projectivization_iff _ _).2 (Submodule.subset_span ⟨2, rfl⟩)

lemma mem_line_iff' {P R : Plane} (h : P ≠ R) (x : Fin 3 → ℝ) (hx : x ≠ 0) :
    mk ℝ x hx ∈ line P R ↔ (Matrix.of ![rep P, rep R, x]).det = 0 := by
  have hh : mk ℝ (rep P) P.rep_ne_zero ≠ mk ℝ (rep R) R.rep_ne_zero := by
    rwa [mk_rep, mk_rep]
  have := mem_line_iff P.rep_ne_zero R.rep_ne_zero hx hh
  rwa [mk_rep, mk_rep] at this

lemma mem_line_rep {P R : Plane} (h : P ≠ R) (X : Plane) :
    X ∈ line P R ↔ (Matrix.of ![rep P, rep R, rep X]).det = 0 := by
  have := mem_line_iff' h (rep X) X.rep_ne_zero
  rwa [mk_rep] at this

lemma onConic_mk (Q : QuadraticForm ℝ (Fin 3 → ℝ)) (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    OnConic Q (mk ℝ v hv) ↔ Q v = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℝ v hv
  unfold OnConic
  rw [← ha, Units.smul_def, QuadraticMap.map_smul]
  simp

lemma mk_ne_iff {v w : Fin 3 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) :
    mk ℝ v hv ≠ mk ℝ w hw ↔ ∀ c : ℝ, v ≠ c • w := by
  rw [ne_eq, mk_eq_mk_iff' ℝ v w hv hw]
  constructor
  · intro h c hc; exact h ⟨c, hc.symm⟩
  · rintro h ⟨c, hc⟩; exact h c hc.symm

lemma matrix_of_symm (M : Matrix (Fin 3) (Fin 3) ℝ) (hs : M.IsSymm) (hd : M.det ≠ 0) :
    (Matrix.toBilin' M).toQuadraticMap.associated.Nondegenerate ∧
    ∀ v, (Matrix.toBilin' M).toQuadraticMap v = dotProduct v (M.mulVec v) := by
  have hsymm : ∀ x y, Matrix.toBilin' M x y = Matrix.toBilin' M y x := by
    intro x y
    simp only [Matrix.toBilin'_apply']
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs.eq, dotProduct_comm]
  have h : QuadraticMap.associated (Matrix.toBilin' M).toQuadraticMap = Matrix.toBilin' M :=
    QuadraticMap.associated_left_inverse ℝ hsymm
  refine ⟨?_, fun v => ?_⟩
  · rw [h]; exact LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ hd
  · simp [Matrix.toBilin'_apply']

lemma matrix_of_form (Q : QuadraticForm ℝ (Fin 3 → ℝ))
    (hn : (QuadraticMap.associated Q).Nondegenerate) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.IsSymm ∧ M.det ≠ 0 ∧
      ∀ v, Q v = dotProduct v (M.mulVec v) := by
  refine ⟨LinearMap.BilinForm.toMatrix' (QuadraticMap.associated Q), ?_, ?_, ?_⟩
  · ext i j
    simp [LinearMap.BilinForm.toMatrix'_apply]
    exact QuadraticMap.associated_isSymm ℝ Q _ _
  · rw [← Matrix.nondegenerate_iff_det_ne_zero]
    exact (LinearMap.BilinForm.nondegenerate_toMatrix'_iff).2 hn
  · intro v
    rw [← QuadraticMap.associated_eq_self_apply ℝ Q v]
    rw [← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']

/-- **A ↔ B.** Each direction transports the hypotheses across the dictionary and uses the other
statement on the transported data; neither proves Pascal's theorem. -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA M p hs hd hp0 hconic hdist
    obtain ⟨hnd, hQ⟩ := matrix_of_symm M hs hd
    set Q := (Matrix.toBilin' M).toQuadraticMap with hQdef
    let P : Fin 6 → Plane := fun i => mk ℝ (p i) (hp0 i)
    have hPne : ∀ i j, i ≠ j → P i ≠ P j := fun i j h => (mk_ne_iff _ _).2 (hdist i j h)
    have hon : ∀ i, OnConic Q (P i) := fun i => (onConic_mk Q _ _).2 (by rw [hQ]; exact hconic i)
    have memv : ∀ i j, i ≠ j → ∀ (x : Fin 3 → ℝ) (hx : x ≠ 0),
        mk ℝ x hx ∈ line (P i) (P j) ↔ B.OnLine (p i) (p j) x :=
      fun i j hij x hx => mem_line_iff (hp0 i) (hp0 j) hx (hPne i j hij)
    obtain ⟨hex, hcol⟩ := hA Q hnd (P 0) (P 1) (P 2) (P 3) (P 4) (P 5)
      (hPne 0 1 (by decide)) (hPne 0 2 (by decide)) (hPne 0 3 (by decide))
      (hPne 0 4 (by decide)) (hPne 0 5 (by decide)) (hPne 1 2 (by decide))
      (hPne 1 3 (by decide)) (hPne 1 4 (by decide)) (hPne 1 5 (by decide))
      (hPne 2 3 (by decide)) (hPne 2 4 (by decide)) (hPne 2 5 (by decide))
      (hPne 3 4 (by decide)) (hPne 3 5 (by decide)) (hPne 4 5 (by decide))
      (hon 0) (hon 1) (hon 2) (hon 3) (hon 4) (hon 5)
    have memr : ∀ i j, i ≠ j → ∀ X : Plane, X ∈ line (P i) (P j) → B.OnLine (p i) (p j) (rep X) :=
      fun i j hij X h => (memv i j hij (rep X) X.rep_ne_zero).1 (by rwa [mk_rep])
    refine ⟨?_, ?_⟩
    · obtain ⟨X, Y, Z, h1, h2, h3, h4, h5, h6⟩ := hex
      exact ⟨rep X, rep Y, rep Z, X.rep_ne_zero, Y.rep_ne_zero, Z.rep_ne_zero,
        memr 0 1 (by decide) X h1, memr 3 4 (by decide) X h2,
        memr 1 2 (by decide) Y h3, memr 4 5 (by decide) Y h4,
        memr 2 3 (by decide) Z h5, memr 5 0 (by decide) Z h6⟩
    · intro X Y Z hX hY hZ h1 h2 h3 h4 h5 h6
      exact (collinear_iff hX hY hZ).1 (hcol _ _ _
        ((memv 0 1 (by decide) X hX).2 h1) ((memv 3 4 (by decide) X hX).2 h2)
        ((memv 1 2 (by decide) Y hY).2 h3) ((memv 4 5 (by decide) Y hY).2 h4)
        ((memv 2 3 (by decide) Z hZ).2 h5) ((memv 5 0 (by decide) Z hZ).2 h6))
  · intro hB Q hnd A' B' C' D' E' F' h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      c0 c1 c2 c3 c4 c5
    obtain ⟨M, hs, hd, hQ⟩ := matrix_of_form Q hnd
    let P : Fin 6 → Plane := ![A', B', C', D', E', F']
    have hPne : ∀ i j, i ≠ j → P i ≠ P j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | assumption | exact Ne.symm ‹_›
    have hon : ∀ i, OnConic Q (P i) := by
      intro i; fin_cases i <;> assumption
    obtain ⟨hex, hcol⟩ := hB M (fun i => rep (P i)) hs hd (fun i => (P i).rep_ne_zero)
      (fun i => by rw [← hQ]; exact hon i)
      (fun i j hij c h => hPne i j hij (by
        have : mk ℝ (rep (P i)) (P i).rep_ne_zero = mk ℝ (rep (P j)) (P j).rep_ne_zero :=
          (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨c, h.symm⟩
        rwa [mk_rep, mk_rep] at this))
    refine ⟨?_, ?_⟩
    · obtain ⟨X, Y, Z, hX, hY, hZ, h1, h2, h3, h4, h5, h6⟩ := hex
      exact ⟨mk ℝ X hX, mk ℝ Y hY, mk ℝ Z hZ,
        (mem_line_iff' h01 X hX).2 h1, (mem_line_iff' h34 X hX).2 h2,
        (mem_line_iff' h12 Y hY).2 h3, (mem_line_iff' h45 Y hY).2 h4,
        (mem_line_iff' h23 Z hZ).2 h5, (mem_line_iff' (Ne.symm h05) Z hZ).2 h6⟩
    · intro X Y Z h1 h2 h3 h4 h5 h6
      have := (collinear_iff X.rep_ne_zero Y.rep_ne_zero Z.rep_ne_zero).2 (hcol _ _ _
        X.rep_ne_zero Y.rep_ne_zero Z.rep_ne_zero
        ((mem_line_rep h01 X).1 h1) ((mem_line_rep h34 X).1 h2)
        ((mem_line_rep h12 Y).1 h3) ((mem_line_rep h45 Y).1 h4)
        ((mem_line_rep h23 Z).1 h5) ((mem_line_rep (Ne.symm h05) Z).1 h6))
      rwa [mk_rep, mk_rep, mk_rep] at this

end TuriMath.PascalHexagon

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareStartNorm
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareStartNorm
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopBubble
import TiltedIsing.Impl.RG.ReferenceUVTorusDilationLog

/-! # Single bare vertices at the C.3 upper boundary -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The C.3 covariance vanishes at coincident sites on the finite
antiperiodic grid by the exact quarter-turn symmetry. -/
theorem nativeUVC3TopSpatialBand_at_zero
    (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (ω : Bool) :
    nativeUVC3TopSpatialBand L hL top h M ω 0 = 0 := by
  have hrot := nativeUVC3TopSpatialBand_quarterTurn L hL top h M ω (0,0)
  let z := nativeUVC3TopSpatialBand L hL top h M ω 0
  have he : z = -(if ω then Complex.I else -Complex.I)*z := by
    unfold z
    rw [show (0 : ℝ × ℝ) = (0,0) from rfl]
    simpa only [neg_zero] using hrot
  have hn : (1 + (if ω then Complex.I else -Complex.I) : ℂ) ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    cases ω <;> norm_num at hre
  have hz : (1 + (if ω then Complex.I else -Complex.I) : ℂ)*z = 0 := by
    linear_combination he
  exact (mul_eq_zero.mp hz).resolve_left hn

private theorem bareSite_eq_of_vertex_eq_and_chirality_eq {r q : ℕ}
    (χ : Fin q → Bool) (a b : JetKernelOneStepInputSlots (referenceUV_bareDegree r q))
    (hab : a.1 = b.1) (hc : referenceUV_bareChirality χ a = referenceUV_bareChirality χ b) :
    referenceUV_bareSite a = referenceUV_bareSite b := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  dsimp only at hab
  subst j
  by_cases hi : i.val < r
  · have ha := a.isLt
    have hb := b.isLt
    simp only [referenceUV_bareDegree, ite_eq_left hi] at ha hb
    simp only [referenceUV_bareChirality, dite_eq_left hi, decide_eq_decide] at hc
    apply Fin.ext
    simp only [referenceUV_bareSite, dite_eq_left hi]
    omega
  · apply Fin.ext
    simp only [referenceUV_bareSite, dite_eq_right hi]

private theorem bareVertexCovariance_eq_zero {r q f : ℕ} (hone : r+q = 1)
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (x : ReferenceUVBarePositions r q) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
      (A.blackPosition x) (A.whitePosition x) = 0 := by
  intro A
  let oneVertex : Subsingleton (Fin (r+q)) := by rw [hone]; infer_instance
  ext i k
  change (if A.blackChirality i = A.whiteChirality k then
    -nativeUVC3TopSpatialBand L hL top h M (A.blackChirality i)
      (A.blackPosition x i-A.whitePosition x k) else 0) = 0
  split_ifs with hc
  swap
  · rfl
  let role := referenceUV_bareRole s.val
  let colors := (Finset.mem_filter.mp s.property).2.1
  let e := firstTreeBalancedRoleEnum role colors
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let b := slot (e (Fin.castAdd _ (Fin.castAdd _ i)))
  let w := slot (e (Fin.castAdd _ (Fin.natAdd _ k)))
  have hbw : referenceUV_bareChirality χ b = referenceUV_bareChirality χ w := hc
  have hp : A.blackPosition x i = A.whitePosition x k :=
    congrArg x (bareSite_eq_of_vertex_eq_and_chirality_eq χ b w (Subsingleton.elim _ _) hbw)
  rw [hp, sub_self, nativeUVC3TopSpatialBand_at_zero, neg_zero]

/-- A single bare interaction or density makes no self-contraction.
Its exact signed position measure is independent of the transported top
dilation and the number of integrated shells, even in the presence of
coincidence terms. -/
theorem nativeUVC3TopCoefficient_singleVertex_eq_empty
    {r q f : ℕ} (hone : r+q = 1)
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    nativeUVC3TopCoefficient L width hL hw top h M r χ α j =
      nativeUVC3TopCoefficient L width hL hw ⟨1, by norm_num⟩ M M r χ α j := by
  classical
  rw [nativeUVC3TopCoefficient_unit_emptyBand]
  let v := nativeUVTorusPotential L width hL hw
  have hordered : nativeUVC3TopOrderedCoefficient (r := r) (f := f) (m := q) L hL v top h M =
      fun χ α j => referenceUV_torusOrderedCoefficient (r := r) L hL v χ α M M 0 j := by
    funext χ α j
    unfold nativeUVC3TopOrderedCoefficient referenceUV_torusOrderedCoefficient referenceUV_anchoredCoefficient
    refine congrArg (fun μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ =>
      (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) • μ) ?_
    apply Finset.sum_congr rfl
    intro s _
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    have hD : (fun x => (monomialBasis A.probeSize).coord A.monomial
        (gaussianCovarianceJointCumulant
          (nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
            (A.blackPosition x) (A.whitePosition x))
          (A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x))))) =
        A.logDensity L hL M M 0 := by
      funext x
      rw [ReferenceUVSelectedCoefficient.logDensity_eq_coord,
        bareVertexCovariance_eq_zero hone L hL v top h M χ s j x]
      have hcov : referenceUV_torusOccurrenceCovariance L hL M M 0 A.blackChirality A.whiteChirality
          (A.blackPosition x) (A.whitePosition x) = 0 := by
        ext i k
        simp [referenceUV_torusOccurrenceCovariance, referenceUV_spatialBand]
      rw [hcov]
    change ((A.measure.withDensity _ (ContinuousLinearMap.mul ℝ ℂ)).map _) =
      A.anchoredLog L hL M M 0 j
    rw [hD, ReferenceUVSelectedCoefficient.anchoredLog]
  unfold nativeUVC3TopCoefficient referenceUV_torusCoefficient
  exact congrArg (fun V => referenceUV_symmetrizeCoefficient V χ α j) hordered

/-- The entire one-vertex part of the positive-degree action after the
partial top has the exact bare joint mass. This separates the two bare
endpoint costs from the connected terms with at least two vertices. -/
theorem nativeUVC3Top_singleVertexJointMass_eq_bare
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (top : NativeUVC3TopDilation) (h M : ℕ) (κ A : ℝ) (γ ζ : ℝ≥0∞) :
    referenceUV_uvJointMass γ ζ (fun r q f => if r+q = 1 then
      nativeUVC3TopSteinerInputMass L width hL hw top M h κ A r q f else 0) =
    referenceUV_uvJointMass γ ζ
      (nativeUVC3TopSteinerInputMass L width hL hw ⟨1, by norm_num⟩ M M κ A) := by
  classical
  suffices hmass : ∀ r q f, (if r+q = 1 then
      nativeUVC3TopSteinerInputMass L width hL hw top M h κ A r q f else 0) =
      nativeUVC3TopSteinerInputMass L width hL hw ⟨1, by norm_num⟩ M M κ A r q f by
    exact congrArg (referenceUV_uvJointMass γ ζ) (funext fun r => funext fun q => funext (hmass r q))
  intro r q f
  by_cases hone : r+q = 1
  · rw [ite_eq_left hone]
    unfold nativeUVC3TopSteinerInputMass
    split_ifs
    · simp only [nativeUVC3TopCoefficient_singleVertex_eq_empty hone L width hL hw top h M]
    · rfl
  · rw [ite_eq_right hone, bareStartMass_eq_zero L width hL hw M κ A hv r q f]
    · exact fun h => hone (congrArg (fun p : ℕ × ℕ × ℕ => p.1+p.2.1) h)
    · exact fun h => hone (congrArg (fun p : ℕ × ℕ × ℕ => p.1+p.2.1) h)

end TiltedIsing.Impl.Reference

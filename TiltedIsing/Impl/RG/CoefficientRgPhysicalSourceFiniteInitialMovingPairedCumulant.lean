-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPairedGauge

/-! # Exact moving finite connected word on a common chart

The ordered paired interaction and bare source vertices use the same
transport. See the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The periodic paired word keeps the original edge scalar at every
vertex, including one-edge source vertices. -/
noncomputable def torusFirstTreesMovingPairedInput
    {n d : ℕ} {E : Type*} (edges : List E) (coef : ℂ)
    (b w : E → GeneratorSpace n × GeneratorSpace d) (k : E → ℂ) :
    GaussianExternalAlgebra n d :=
  coef • (edges.map fun e =>
    k e • (ExteriorAlgebra.ι ℂ (b e) * ExteriorAlgebra.ι ℂ (w e))).prod

/-- The finite moving periodic cumulant retains precisely the product
of the output phases after the lifted paired-word substitution.
The fast and slow multipliers may be the actual moving samples at
any admissible chart parameter. -/
theorem torusFirstTrees_movingPeriodicPairedCumulant_eq
    {n d r : ℕ} (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (mFast mSlow : ℝ × ℝ → ℂ)
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (edges : Fin r → List (Fin n × Fin n)) (coef : Fin r → ℂ)
    (hadj : ∀ v e, e ∈ edges v →
      honeycomb.Adj (blackVertex (site e.1)) (whiteVertex (site e.2)))
    (U : Finset (Fin (2*d))) :
    let R := torusFirstStepModeCoordinates
    let V := torusFirstTreesMovingPeriodicField T y mSlow site out rB rW
    let L := torusFirstTreesLocalConnectedField (R ∘ site)
      (fun i => (R (out i).1, (out i).2)) rB rW (torusFirstStepMovingLocalRow T y mSlow)
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
      torusFirstStepModeGauge y * torusFirstStepMovingPeriodicRow T y mFast
        (↑(R (site i) - R (site j)) : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    let G : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
      torusFirstStepMovingLocalRow T y mFast (R (site i) - R (site j))
    let k (e : Fin n × Fin n) := rgBerezinEdgeCoefficient T w y
      (rgPlanarEdgeOrbit T (blackVertex (site e.1), whiteVertex (site e.2)))
    let K (e : Fin n × Fin n) := rgPlanarBerezinEdgeCoefficient w (fun _ => 1)
      (blackVertex (site e.1), whiteVertex (site e.2))
    let X v := torusFirstTreesMovingPairedInput (edges v) (coef v)
      (fun e => V (e.1, true)) (fun e => V (e.2, false)) k
    let Y v := torusFirstTreesMovingPairedInput (edges v) (coef v)
      (fun e => L (e.1, true)) (fun e => L (e.2, false)) K
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant C X) =
      (∏ j ∈ U, torusFirstTreesLocalOutputGauge y (out j)) *
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant G Y) := by
  classical
  intro R V L C G k K X Y
  let b i := torusFirstTreesWhiteSiteGauge y (site i)
  let a i := torusFirstTreesBlackSiteGauge y (site i)
  have hC : C = Matrix.of (fun i j => b i * G i j * a j) := by
    ext i j
    exact torusFirstStep_movingFastRow_eq_gaugedLocal T y mFast (site i) (site j)
  have hK v (e : Fin n × Fin n) (he : e ∈ edges v) :
      k e * (a e.1 * b e.2) = K e := by
    obtain ⟨j, hj⟩ := (honeycomb_adj_black_iff (site e.1) _).mp (hadj v e he)
    have h := torusFirstTrees_movingEdgeCoefficient_mul_siteGauges T w y hy₀ hy₁ hy₂ (site e.1) j
    dsimp only at h
    have hz : site e.2 = honeycombNeighborCoord (site e.1) j := congrArg Prod.fst hj
    simpa only [k, K, a, b, hz] using h
  rw [hC]
  exact torusFirstTrees_localPairedCumulant_of_fieldGauges G b a
    (fun j => torusFirstTreesLocalOutputGauge y (out j)) edges coef
    (fun e => V (e.1, true)) (fun e => V (e.2, false))
    (fun e => L (e.1, true)) (fun e => L (e.2, false))
    (fun e => a e.1) (fun e => b e.2) k K U
    (fun _ e _ => torusFirstTrees_movingPeriodicField_gauge T y mSlow site out rB rW (e.1, true))
    (fun _ e _ => torusFirstTrees_movingPeriodicField_gauge T y mSlow site out rB rW (e.2, false))
    hK

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPairedCumulant
import TiltedIsing.Impl.RG.TorusFirstTreesProjectedSiteCumulant

/-! # Quotient-site reindexing of the moving cumulant

The two colour-specific pullbacks are the restrictions of the original
characters to the lifted sites. Reordering complete pairs preserves
the signed exterior word (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The moving finite covariance on the full quotient site space. -/
noncomputable def torusFirstTreesMovingSiteCovariance
    (T : RGTorusShape) (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ) :
    Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ :=
  let ix := torusFirstStepModeQuotientEquiv T ∘ rgBerezinCoordinateIndex T
  Matrix.of fun i j => torusFirstStepModeGauge y *
    torusFirstStepMovingPeriodicRow T y m (ix i - ix j)

/-- One moving finite field written on the original quotient site space. -/
noncomputable def torusFirstTreesMovingSiteVector
    (T : RGTorusShape) (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ) (rB rW : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Bool) :
    GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × GeneratorSpace d :=
  let mode := torusFirstStepModeQuotientEquiv T
  let q := mode (rgBerezinCoordinateIndex T p.1)
  let E := torusFirstStepMovingPeriodicRow T y m
  if p.2 then (whiteVector p.1, fun j =>
    if (out j).2 then -(rB : ℂ) * E (mode (out j).1 - q) else 0)
  else (blackVector p.1, fun j =>
    if (out j).2 then 0 else (rW : ℂ) * E (q - mode (out j).1))

/-- The moving finite paired word, using the original edge orbit labels. -/
noncomputable def torusFirstTreesMovingSiteInput
    {T : RGTorusShape} (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (m : ℝ × ℝ → ℂ) (rB rW : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : RGTorusPattern T) (coef : ℂ) :
    GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d :=
  let ix := (rgBerezinCoordinateIndex T).symm
  let V := torusFirstTreesMovingSiteVector T y m rB rW out
  torusFirstTreesMovingPairedInput P.val.toList coef
    (fun e => V (ix (rgBerezinBlackEndpoint e).1, true))
    (fun e => V (ix (rgBerezinWhiteEndpoint e).1, false))
    (rgBerezinEdgeCoefficient T w y)

private theorem movingPairedInput_perm {n d : ℕ} {E : Type*} {s t : List E}
    (h : s.Perm t) (coef : ℂ) (b w : E → GeneratorSpace n × GeneratorSpace d) (k : E → ℂ) :
    torusFirstTreesMovingPairedInput s coef b w k =
      torusFirstTreesMovingPairedInput t coef b w k := by
  have hp (l : List E) :
      (l.map fun e => k e • (ExteriorAlgebra.ι ℂ (b e) * ExteriorAlgebra.ι ℂ (w e))).prod =
        (l.map k).prod • (l.map fun e =>
          ExteriorAlgebra.ι ℂ (b e) * ExteriorAlgebra.ι ℂ (w e)).prod := by
    induction l with
    | nil => simp
    | cons e l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  unfold torusFirstTreesMovingPairedInput
  rw [hp, hp, (h.map k).prod_eq, torusFirstTrees_paired_list_perm b w h]

/-- Reindexing the physical quotient-site connected coefficient on the
specified edge chart preserves the full exterior polynomial. The
site restriction is allowed to repeat a position across input vertices. -/
theorem torusFirstTrees_movingSiteCumulant_eq_localPeriodic_of_edges
    {T : RGTorusShape} {n d r : ℕ} (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (mFast mSlow : ℝ × ℝ → ℂ)
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (P : Fin r → RGTorusPattern T)
    (edges : Fin r → List (Fin n × Fin n)) (coef : Fin r → ℂ)
    (hadj : ∀ v e, e ∈ edges v → honeycomb.Adj (blackVertex (site e.1)) (whiteVertex (site e.2)))
    (hproj : ∀ v, ((edges v).map (fun e => rgPlanarEdgeOrbit T
      (blackVertex (site e.1), whiteVertex (site e.2)))).Perm (P v).val.toList) :
    let Γ := rgPeriodLattice T.basis
    let R := torusFirstStepModeCoordinates
    let V := torusFirstTreesMovingPeriodicField T y mSlow site out rB rW
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
      torusFirstStepModeGauge y * torusFirstStepMovingPeriodicRow T y mFast
        (↑(R (site i) - R (site j)) : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    let k (e : Fin n × Fin n) := rgBerezinEdgeCoefficient T w y
      (rgPlanarEdgeOrbit T (blackVertex (site e.1), whiteVertex (site e.2)))
    let X v := torusFirstTreesMovingPairedInput (edges v) (coef v)
      (fun e => V (e.1, true)) (fun e => V (e.2, false)) k
    gaussianCovarianceJointCumulant (torusFirstTreesMovingSiteCovariance T y mFast)
      (fun v => torusFirstTreesMovingSiteInput w y mSlow rB rW
        (quotientHex Γ ∘ out) (P v) (coef v)) =
      gaussianCovarianceJointCumulant C X := by
  classical
  intro Γ R V C k X
  let Γm := torusFirstStepModePeriodLattice T
  let π := QuotientAddGroup.mk' Γ
  let ix (i : Fin n) := (rgBerezinCoordinateIndex T).symm (π (site i))
  let J := gaussianExternalGeneratorMap (d := d) ix ix
  let G := torusFirstTreesMovingSiteCovariance T y mFast
  let field := torusFirstTreesMovingSiteVector T y mSlow rB rW (quotientHex Γ ∘ out)
  have hsub (x z : HexCoord) : (↑(x-z) : HexCoord ⧸ Γm) = (↑x : HexCoord ⧸ Γm) - ↑z :=
    map_sub (QuotientAddGroup.mk' Γm) x z
  have hidx (i : Fin n) : rgBerezinCoordinateIndex T (ix i) = (↑(site i) : HexCoord ⧸ Γ) :=
    Equiv.apply_symm_apply _ _
  have hC : G.submatrix ix ix = C := by
    ext i j
    simp only [Matrix.submatrix_apply, G, C, torusFirstTreesMovingSiteCovariance,
      Matrix.of_apply, Function.comp_apply, hidx, hsub]
    rfl
  have hfield (i : Fin n) (b : Bool) : J (V (i,b)) = field (ix i,b) := by
    cases b <;> apply Prod.ext
    · simp [V, torusFirstTreesMovingPeriodicField, field, torusFirstTreesMovingSiteVector,
        J, gaussianExternalGeneratorMap]
    · funext j
      simp [V, torusFirstTreesMovingPeriodicField, field, torusFirstTreesMovingSiteVector,
        J, gaussianExternalGeneratorMap, quotientHex, hidx, hsub]
      rfl
    · simp [V, torusFirstTreesMovingPeriodicField, field, torusFirstTreesMovingSiteVector,
        J, gaussianExternalGeneratorMap]
    · funext j
      simp [V, torusFirstTreesMovingPeriodicField, field, torusFirstTreesMovingSiteVector,
        J, gaussianExternalGeneratorMap, quotientHex, hidx, hsub]
      rfl
  have h := gaussianCovarianceJointCumulant_naturality G ix ix X
  rw [hC] at h
  refine Eq.trans ?_ h
  congr 1
  funext v
  let orbit (e : Fin n × Fin n) := rgPlanarEdgeOrbit T
    (blackVertex (site e.1), whiteVertex (site e.2))
  let bf (e : RGTorusEdgeOrbit T) :=
    field ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1, true)
  let wf (e : RGTorusEdgeOrbit T) :=
    field ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1, false)
  let K := rgBerezinEdgeCoefficient T w y
  change torusFirstTreesMovingPairedInput (P v).val.toList (coef v) bf wf K =
    ExteriorAlgebra.map J (X v)
  rw [movingPairedInput_perm (hproj v).symm (coef v) bf wf K]
  simp only [torusFirstTreesMovingPairedInput, X, List.map_map, Function.comp_def,
    map_smul, map_list_prod, map_mul, ExteriorAlgebra.map_apply_ι, hfield]
  apply congrArg (fun z : GaussianExternalAlgebra _ d => coef v • z)
  apply congrArg List.prod
  apply List.map_congr_left
  intro e he
  have hw : rgBerezinWhiteEndpoint (orbit e) =
      quotientHex Γ (whiteVertex (site e.2)) := by
    unfold orbit rgBerezinWhiteEndpoint rgTorusEdgeWhiteEndpoint rgPlanarEdgeOrbit
    change quotientNeighbor _ (quotientHex _ (blackVertex (site e.1))) _ = _
    rw [quotientNeighbor_mk, lozengeNeighbor_edgeOrientation (hadj v e he)]
  have hb : bf (orbit e) = field (ix e.1,true) := rfl
  have hwf : wf (orbit e) = field (ix e.2,false) := by
    unfold wf
    rw [hw]
    rfl
  change K (orbit e) • (ExteriorAlgebra.ι ℂ (bf (orbit e)) *
    ExteriorAlgebra.ι ℂ (wf (orbit e))) = _
  rw [hb, hwf]

end TiltedIsing.Impl.RG

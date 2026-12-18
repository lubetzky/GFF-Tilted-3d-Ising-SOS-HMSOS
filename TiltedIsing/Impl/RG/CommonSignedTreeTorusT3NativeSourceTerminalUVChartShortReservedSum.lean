-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortSelectedSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortLineCap

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51
open scoped ENNReal

/-- Sum the signed short-chart bounds using the weighted line mass and
the price reserve on the original rooted endpoint cap. -/
theorem physicalT3_uvSmoothChart_shortNorm_le_of_slotReserve_and_selectedMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {m : ℕ}
    (word : Fin (m+1) → E)
    (f : HexCoord → ℝ) (hf : ∀ x, 0 ≤ f x)
    {κ s t K η reserve L : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hK : 1 ≤ K)
    (hη : 0 < η) (hreserve : t * K + 2 * κ * Real.sqrt s ≤ reserve)
    (A : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → ℝ≥0∞)
    (δ Z : ℝ≥0∞) {charge B : ℝ} (hCharge : 0 < charge) (hB : 0 ≤ B)
    (hBudget : 12 * δ * Z ≤ ENNReal.ofReal (charge * B)) :
    let α := κ * Real.sqrt s
    let n p := ((physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length : ℝ)
    let activity p := ENNReal.ofReal (Real.exp (-reserve * n p)) * A p
    let C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) _ ℂ :=
      fun i j => (vacuumShortQuotientLine T f (rgBerezinCoordinateIndex T i)
        (rgBerezinCoordinateIndex T j) : ℂ)
    let I := {i : PhysicalT3UVChartFibre T word // VacuumRegularInputs D i.2.2.1.val}
    let a (i : I) := physicalT3_uvSmoothChartRegularHistory D word i.val i.property
    let short (i : I) := (a i).treeLength hT ((a i).shortestLift hT) < vacuumTreeSystole T / 4
    let Chart := SourcedJetChart (torusFirstStepModePeriodLattice T)
    Summable (fun x => firstIntegrationSpatialWeight α x * f x) →
    (∑' x, firstIntegrationSpatialWeight α x * f x) ≤ L →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal η) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    4 * (ENNReal.ofReal (8 * K * L) * δ / ENNReal.ofReal η) ≤ 1/4 →
    ∀ (torus : I → Chart) (plane : (Σ i : I, (a i).Lifts hT) → Chart),
      let difference (i : {i : I // short i}) :=
        ‖torus i.val - plane ⟨i.val, (a i.val).shortestLift hT⟩‖
      (∀ i : {i : I // short i},
        let p := i.val.val.2.2.1.val
        let h := i.val.val.2.2.2
        ENNReal.ofReal (charge * difference i) ≤
          (ENNReal.ofReal (t^h.degree) *
            (h.selectedMass α C * (ENNReal.ofReal (K^(h.degree + i.val.val.1)) *
              ∏ v, ENNReal.ofReal (Real.exp (2*α*(torusFirstTreesInputSupport (p v)).card)) *
                activity (p v)))) /
            ((i.val.val.1+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) * Z) →
      Summable difference ∧ (∑' i, difference i) ≤ B := by
  intro α n activity C I a short Chart hSum hMass hRoot hBranch torus plane difference hPoint
  have hLine := vacuumShortSupportLine_weightedPrice_row_le T
    (fun x => firstIntegrationSpatialWeight α x * f x)
    (fun x => mul_nonneg (Real.exp_nonneg _) (hf x)) hSum (zero_le_one.trans hK) hMass
  have hBase := physicalT3_uvShortSmooth_rootedCap_of_slotReserve A δ hreserve hRoot
  refine physicalT3_uvSmoothChart_shortNorm_le_of_selectedMass D hT word f hf
    hκ hs ht hK hη activity (ENNReal.ofReal (8 * K * L)) δ Z hCharge hB hBudget
    hSum hLine ?_ hBranch torus plane hPoint
  intro x
  refine le_trans (le_of_eq ?_) (hBase x)
  apply tsum_congr
  intro p
  split_ifs
  · let u := t * K * n p
    let v := 2 * κ * Real.sqrt s * (torusFirstTreesInputSupport p).card
    have hRate : 2 * α * (torusFirstTreesInputSupport p).card = v := by
      dsimp only [α, v]
      ring
    congr 1
    change ENNReal.ofReal (Real.exp u) *
        (ENNReal.ofReal (Real.exp (2 * α * (torusFirstTreesInputSupport p).card)) * activity p) =
      ENNReal.ofReal (Real.exp (u + v)) * activity p
    rw [hRate, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
  · rfl

end TiltedIsing.Impl.RG.Packet3

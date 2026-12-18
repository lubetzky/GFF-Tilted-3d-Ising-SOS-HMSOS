-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortRootedTupleNorm
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortSlotCount

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51
open scoped ENNReal

private theorem short_selected_tsum_le {H : Type*} [Fintype H] {valid : H → Prop}
    (d : Subtype valid → ℝ≥0∞) (mass : H → ℝ≥0∞) (a b Z B : ℝ≥0∞)
    (hPoint : ∀ h, d h ≤ mass h / a / b * Z) (hCount : (∑ h, mass h) ≤ B) :
    (∑' h, d h) ≤ B / a / b * Z := by
  refine (ENNReal.tsum_le_tsum hPoint).trans ?_
  refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun h => mass h / a / b * Z)).trans ?_
  rw [tsum_fintype]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' hCount le_rfl) le_rfl) le_rfl

/-- The weighted selected-line estimate suffices to sum the short chart difference over all
connected orders and source allocations. The endpoint charge pays the spatial weight on the
incoming supports, and the slot count pays the full scalar price at emitted degree plus order. -/
theorem physicalT3_uvSmoothChart_shortNorm_le_of_selectedMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {m : ℕ}
    (word : Fin (m+1) → E)
    (f : HexCoord → ℝ) (hf : ∀ x, 0 ≤ f x)
    {κ s t K η : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hK : 1 ≤ K)
    (hη : 0 < η)
    (A : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → ℝ≥0∞)
    (G δ Z : ℝ≥0∞) {charge B : ℝ} (hCharge : 0 < charge) (hB : 0 ≤ B)
    (hBudget : 12 * δ * Z ≤ ENNReal.ofReal (charge * B)) :
    let α := κ * Real.sqrt s
    let line x y := ENNReal.ofReal K *
      (2 * vacuumShortSupportLine T (fun x => firstIntegrationSpatialWeight α x * f x) x y)
    let activity p := ENNReal.ofReal (Real.exp (2*α*(torusFirstTreesInputSupport p).card)) * A p
    let base p := ENNReal.ofReal (Real.exp ((t*K) *
      ((physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length : ℝ))) * activity p
    let C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) _ ℂ :=
      fun i j => (vacuumShortQuotientLine T f (rgBerezinCoordinateIndex T i)
        (rgBerezinCoordinateIndex T j) : ℂ)
    let I := {i : PhysicalT3UVChartFibre T word // VacuumRegularInputs D i.2.2.1.val}
    let a (i : I) := physicalT3_uvSmoothChartRegularHistory D word i.val i.property
    let short (i : I) := (a i).treeLength hT ((a i).shortestLift hT) < vacuumTreeSystole T / 4
    let Chart := SourcedJetChart (torusFirstStepModePeriodLattice T)
    Summable (fun x => firstIntegrationSpatialWeight α x * f x) →
    (∀ x, (∑' y, line x y) ≤ G) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      base p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal η) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    4 * (G * δ / ENNReal.ofReal η) ≤ 1/4 →
    ∀ (torus : I → Chart) (plane : (Σ i : I, (a i).Lifts hT) → Chart),
      let difference (i : {i : I // short i}) :=
        ‖torus i.val - plane ⟨i.val, (a i.val).shortestLift hT⟩‖
      (∀ i : {i : I // short i},
        let p := i.val.val.2.2.1.val
        let h := i.val.val.2.2.2
        ENNReal.ofReal (charge * difference i) ≤
          (ENNReal.ofReal (t^h.degree) *
            (h.selectedMass α C *
              (ENNReal.ofReal (K^(h.degree + i.val.val.1)) * ∏ v, activity (p v)))) /
            ((i.val.val.1+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) * Z) →
      Summable difference ∧ (∑' i, difference i) ≤ B := by
  classical
  intro α line activity base C I a short Chart hSum hLine hBase hBranch torus plane difference hPoint
  have hSymm : ∀ x y, line x y = line y x := by
    intro x y
    simp only [line, vacuumShortSupportLine, add_comm]
  let chargedTorus (i : I) := (charge : ℂ) • torus i
  let chargedPlane (j : Σ i : I, (a i).Lifts hT) := (charge : ℂ) • plane j
  let chargedDiff (i : {i : I // short i}) :=
    ‖chargedTorus i.val - chargedPlane ⟨i.val, (a i.val).shortestLift hT⟩‖
  have hScale (i : {i : I // short i}) : chargedDiff i = charge * difference i := by
    simp only [chargedDiff, chargedTorus, chargedPlane, ← smul_sub, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hCharge.le, difference]
  have hRooted := physicalT3_uvSmoothChart_shortNorm_le_of_tupleBounds D hT word base line hSymm
    hη G δ hLine hBase hBranch Z (mul_nonneg hCharge.le hB) hBudget chargedTorus chargedPlane
  have hTuple := hRooted (by
    intro k owner p
    let bound (h : UVNativeTupleHistory p.val) :=
      h.selectedMass α C * (ENNReal.ofReal (K^(h.degree+k)) * ∏ v, activity (p.val v))
    have hCount := UVNativeTupleHistory.shortWeightedMass_sum_le_of_fullSlotPrices
      (P := p.val) f hf (α := α) (mul_nonneg hκ (Real.sqrt_nonneg s))
      hSum bound activity ht hK (fun _ => le_rfl)
    refine short_selected_tsum_le _ (fun h => ENNReal.ofReal (t^h.degree) * bound h)
      _ _ Z _ ?_ hCount
    intro h
    let i : {i : I // short i} :=
      ⟨⟨⟨k,owner,p,h.val⟩,h.property.choose⟩,h.property.choose_spec⟩
    change ENNReal.ofReal (chargedDiff i) ≤ _
    rw [hScale i]
    exact hPoint i)
  have hSummable : Summable chargedDiff := hTuple.1
  have hAbs : Summable difference :=
    (summable_mul_left_iff hCharge.ne').mp (hSummable.congr hScale)
  have hNorm : (∑' i, chargedDiff i) ≤ charge * B := hTuple.2
  simp only [hScale, tsum_mul_left] at hNorm
  exact ⟨hAbs, le_of_mul_le_mul_left hNorm hCharge⟩

end TiltedIsing.Impl.RG.Packet3

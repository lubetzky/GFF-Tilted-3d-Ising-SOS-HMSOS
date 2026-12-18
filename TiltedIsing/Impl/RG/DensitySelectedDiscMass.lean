-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityInitialDiscMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareDegree
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareGlobal
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialUniform
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Weak51
open scoped NNReal ENNReal

private theorem movingFirstStepBareSingleEdge_degreeRootedMass_le
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : TorusFirstTreesPlanarSourceEdge) {a c : ℝ} (ha : 0 ≤ a)
    (haC : 2 * a ≤ C.externalExponent) :
    let U := movingFirstStepBareSingleEdge D β ξ K q L M sites E
    (∑' S : {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty},
      ENNReal.ofReal (‖U S.val‖ * c ^ S.val.card *
        Real.exp (a * anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S.val)))) ≤
      ENNReal.ofReal (c ^ 2 * (Real.exp (4 * a) *
        (2 * Real.exp (2 * a) * C.externalMass) ^ 2)) := by
  intro U
  let I := {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty}
  have hDegree (S : I) : ‖U S.val‖ * c ^ S.val.card = c^2 * ‖U S.val‖ := by
    by_cases h : S.val.card = 2
    · rw [h, mul_comm]
    · rw [show U S.val = 0 from
        movingFirstStepBareSingleEdge_eq_zero_of_card D β ξ K q L M sites E S.val S.property.2 h]
      simp
  simp_rw [hDegree, mul_assoc, ENNReal.ofReal_mul (sq_nonneg c), ENNReal.tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ((movingFirstStepBareSingleEdge_rootedMass_le
    D β ξ K q L M sites E a ha haC).trans ?_) bot_le
  have hWeight := rgPlanarBerezinEdgeCoefficient_norm_le_one K.weights (fun _ => 1) (by simp) E.val
  have hCost : occurrenceEdgeCost (torusFirstTreesBulkOccurrence E.val.1)
      (torusFirstTreesBulkOccurrence E.val.2) ≤ 2 := by
    simpa only [firstTreeOccurrenceEdgeCost_eq, firstTreeOccurrencePosition,
      torusFirstTrees_bulkOccurrence_coordinate_eq_planar] using
      firstTreePlanarOccurrence_edge_bound E.property.1
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right hWeight (by positivity)).trans ?_
  rw [one_mul]
  have hExp : Real.exp (2*a * occurrenceEdgeCost (torusFirstTreesBulkOccurrence E.val.1)
      (torusFirstTreesBulkOccurrence E.val.2)) ≤ Real.exp (4*a) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hCost (show 0 ≤ 2 * a by positivity)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hExp
    (sq_nonneg (2 * Real.exp (2*a) * C.externalMass))

local instance packet8SelectedDiscFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The one-edge defect pays for the full disc mass of the difference.
Adding the quadratic bare mass bounds the singleton itself with constants
depending only on the chart and the chosen weights. -/
theorem Packet8NativeTrajectoryAt.initialDiscMasses_of_rootedDefect
    {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (r : Fin 3)
    {a c B κ ρ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (hc : 0 < c) (hB : 0 ≤ B)
    (haC : 2 * a ≤ T.packetOne.C.externalExponent)
    (hSpace : κ * Real.sqrt T.scale.val ≤ a)
    (hDegree : 2 * ρ * Real.sqrt T.scale.val ≤ c) :
    let P := T.packetOne
    let E := hmsosSampledPlanarSourceEdge (0, r)
    let U := movingFirstStepBareSingleEdge (F.D.slice β) β (x, y) (P.K T.weight) T.parameter
      P.packingSize (P.packing T.weight) T.sites E
    let M (S : Finset FieldOccurrence) := T.bulk S (Finsupp.single (0, r) 1)
    let lift W := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel W T.outer.shell.p)
    let s := infraredScale T.outer.shell 0
    let mass (W : SourceRGRawKernel) (i : HmsosSampledSourceCoefficient) :=
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖W i.1 i.2.1 i.2.2‖
    let Ucap := c^2 * (Real.exp (4*a) * (2 * Real.exp (2*a) * P.C.externalMass)^2)
    (∑' S : {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty},
      ENNReal.ofReal (‖M S.val - U S.val‖ * c ^ S.val.card *
        Real.exp (a * anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S.val)))) ≤
        ENNReal.ofReal B →
    (Summable (mass (sourceRGRawSub (lift M) (lift U))) ∧
      (∑' i, mass (sourceRGRawSub (lift M) (lift U)) i) ≤ (s^2)⁻¹ * B) ∧
    (Summable (mass (lift M)) ∧ (∑' i, mass (lift M) i) ≤ (s^2)⁻¹ * (B + Ucap)) := by
  intro P E U M lift s mass Ucap hMass
  have hs : s = T.scale.val := outerScale_zero_eq T
  have hs₀ : 0 < s := hs.symm ▸ T.scale.property
  have hDefect : lift (fun S => M S - U S) = sourceRGRawSub (lift M) (lift U) := by
    funext n A z
    by_cases h : 2 ≤ n ∧ ∀ i, (A i).2 = JetMultiIndex.zero
    · simp only [lift, sourceRGRawSub, coefficientRgZeroJetRaw, ite_eq_left h,
        coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport, mul_sub, sub_mul]
    · simp [lift, sourceRGRawSub, coefficientRgZeroJetRaw, h]
  have hBare := movingFirstStepBareSingleEdge_degreeRootedMass_le (F.D.slice β) β (x, y)
    (P.K T.weight) T.parameter P.packingSize (P.packing T.weight) T.sites E ha haC (c := c)
  have hUcap : 0 ≤ Ucap := by dsimp [Ucap]; positivity
  refine ⟨?_, ?_⟩
  · rw [← hDefect]
    exact sourceRGRawInitial_discMass_le_of_rootedMass r (fun S => M S - U S) T.outer.shell.p
      hs₀ hκ hρ hc hB (hs.symm ▸ hSpace) (hs.symm ▸ hDegree) hMass
  · refine sourceRGRawInitial_discMass_le_of_rootedMass r M T.outer.shell.p
      hs₀ hκ hρ hc (add_nonneg hB hUcap) (hs.symm ▸ hSpace) (hs.symm ▸ hDegree) ?_
    let I := {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty}
    let m (W : Finset FieldOccurrence → ℂ) (S : I) :=
      ENNReal.ofReal (‖W S.val‖ * c ^ S.val.card *
        Real.exp (a * anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S.val)))
    change (∑' S : I, m M S) ≤ ENNReal.ofReal (B + Ucap)
    rw [ENNReal.ofReal_add hB hUcap]
    calc
      _ ≤ ∑' S : I, (m (fun V => M V - U V) S + m U S) := by
        apply ENNReal.tsum_le_tsum
        intro S
        dsimp only [m]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, ← add_mul]
        have hTriangle : ‖M S.val‖ ≤ ‖M S.val - U S.val‖ + ‖U S.val‖ := by
          simpa only [sub_add_cancel] using norm_add_le (M S.val - U S.val) (U S.val)
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hTriangle (by positivity)) (by positivity))
      _ ≤ _ := by
        rw [ENNReal.tsum_add]
        exact add_le_add hMass hBare

/-- A rooted defect of size (B d) and an outer input of size (A d)
give the positive bare-phase calibration on this member. The full
singleton mass is bounded using (d leq 1). -/
theorem Packet8NativeTrajectoryAt.density_zero_close_of_rootedDefect_and_outerNorm
    {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {a c K : P188.Pos} {R σ : ℝ≥0}
    (hR : 0 < R) (hT : P188.Corrected T a c K R) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    (r : Fin 3) (ω : Fin 2) {b cDeg A B κ ρ c₁ cΓ : ℝ}
    (hb₀ : 0 ≤ b) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hc : 0 < cDeg)
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hbC : 2 * b ≤ T.packetOne.C.externalExponent)
    (hSpace : κ * Real.sqrt T.scale.val ≤ b)
    (hDegree : 2 * ρ * Real.sqrt T.scale.val ≤ cDeg)
    (hBranch : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hSelf : Real.sqrt (1 / 2 : ℝ) + Real.sqrt cΓ / ρ ≤ 4 / 5) :
    let P := T.packetOne
    let E := hmsosSampledPlanarSourceEdge (0, r)
    let U := movingFirstStepBareSingleEdge (F.D.slice β) β (x, y) (P.K T.weight) T.parameter
      P.packingSize (P.packing T.weight) T.sites E
    let M (S : Finset FieldOccurrence) := T.bulk S (Finsupp.single (0, r) 1)
    let s := infraredScale T.outer.shell 0
    let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
    let Ucap := cDeg^2 * (Real.exp (4*b) * (2 * Real.exp (2*b) * P.C.externalMass)^2)
    let Cself := (4 / ρ^2) * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2
    let Cbranch := s / ρ^2 * (2 * (c₁ / cΓ))
    Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) →
    T.outerInput.FiniteAt κ ρ s →
    (c₁ / cΓ) * (T.outerInput.normAt κ ρ s).toReal ≤ 1/2 →
    (T.outerInput.normAt κ ρ s).toReal ≤ A * d →
    (∑' S : {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty},
        ENNReal.ofReal (‖M S.val - U S.val‖ * cDeg ^ S.val.card *
          Real.exp (b * anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S.val)))) ≤
      ENNReal.ofReal (B*d) →
    ‖T.density 0 r ω - (coefficientRgLiquidEdgeWeight w r : ℂ) *
      Complex.exp (Complex.I * (Height.heightTestAngle
        (packet8ModeMomentum (WithLp.toLp 2 ![(T.native.shell.p ω).1, (T.native.shell.p ω).2]))
        (honeycombNeighborCoord (0, 0) r) : ℂ))‖ ≤
      (B/cDeg^2 + (Cself * s * ((s^2)⁻¹ * B) + Cbranch * A * ((s^2)⁻¹ * (B + Ucap)))) * d := by
  intro P E U M s g Ucap Cself Cbranch hG hFinite hSmall hOrd hMass
  obtain ⟨hDefect, hFull⟩ :=
    T.initialDiscMasses_of_rootedDefect r hb₀ hκ hρ.le hc (mul_nonneg hB hd)
      hbC hSpace hDegree hMass
  have hRaw := T.initialBulkDefect_absoluteMass_le_of_rootedMass r ω hb₀ hc
    (mul_nonneg hB hd) hMass
  have hDebt : (s^2)⁻¹ * (B*d) = ((s^2)⁻¹ * B)*d := by ring
  have hFullBound : (s^2)⁻¹ * (B*d + Ucap) ≤ (s^2)⁻¹ * (B + Ucap) := by
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_of_le_one_right hB hd₁) le_rfl) (inv_nonneg.mpr (sq_nonneg s))
  have hRow :=
    T.initialOuterCorrection_absoluteMass_le_of_discMasses r ω hρ hBranch hSelf
      hG hFinite hSmall hOrd hDefect.1 (hDefect.2.trans_eq hDebt) hFull.1
      (hFull.2.trans hFullBound)
  refine T.density_zero_close_of_initialRowMass hR hT hσ hMarked r ω hRaw.1 hRow.1 ?_ hRow.2
  exact hRaw.2.trans_eq (by ring)

end TiltedIsing.Impl.RG

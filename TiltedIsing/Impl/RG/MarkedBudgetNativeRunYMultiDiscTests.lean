-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysicalJointMass
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYMultiReceiving
import Mathlib.Tactic

/-! # Multi-source receiving tests from the incoming disc bounds -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The two actual incoming families give the joint absolute root hypotheses
for the colour-masked comparison on the same shell. -/
theorem p8YOrderedField_jointPositions_of_colorInvariant_and_discReserves
    (j : ℕ) {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ)
    (hI : P8YColorInductionInvariantAt T j κ ρ) (l : SourceWord) (hl : 0 < l.length)
    {n : ℕ} (α : Fin n → JetLeg) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let P := D.input (B.state j).1 (B.state j).2
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let s := infraredScale T.native.shell j
    let g := sourceRGPairing T.native T.shells j
    let ζ := T.prescription.normalization j
    let N : SourceWord → Raw := fun v n a x => T.signedLatticeReadout j n a x v.get
    P.FiniteAt κ ρ s → V.FiniteAt κ ρ s →
    ((c₁ / cΓ) / 2 * (P.normAt κ ρ s).toReal < 1) →
    ((c₁ / cΓ) / 2 * (V.normAt κ ρ s).toReal < 1) →
    ζ ≠ 0 →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5) →
    ∀ W ∈ ({B.sourcePrepared j, N} : Set (SourceWord → Raw)),
      Summable fun z : (Fin n → Pt) × OrderedFieldRoot => ‖orderedFieldRoot g W l z.2 n α z.1‖ := by
  intro B D P V s g ζ N hP hV hPsmall hVsmall hζ hBranch hSelf W hW
  obtain ⟨_, ⟨G⟩⟩ := H.1
  have hU₀ : B.sourcePrepared j [] = P.value := by
    simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput, P, D]
  have hN₀ : N [] = V.value := by
    funext n a x
    exact T.signedLatticeReadout_zero_order j n a x ([] : SourceWord).get
  rcases Set.mem_insert_iff.mp hW with rfl | hW
  · exact orderedFieldRoot_jointPositions_of_incomingDiscMass G hs hρ P hP (B.sourcePrepared j)
      hU₀ (fun v hv => by simpa only [List.ofFn_get] using (hI.2.1 hv v.get).1)
      l hl ζ hζ hPsmall hBranch hSelf α
  · obtain rfl := Set.mem_singleton_iff.mp hW
    exact orderedFieldRoot_jointPositions_of_incomingDiscMass G hs hρ V hV N hN₀
      (fun v hv => (hI.2.1 hv v.get).2) l hl ζ hζ hVsmall hBranch hSelf α

/-- The incoming disc reserves supply the common normalized test before
any singleton localization is applied. -/
theorem p8YNormalizedOrderedField_tested_eq_of_discReserves
    (j : ℕ) {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ)
    (hI : P8YColorInductionInvariantAt T j κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      (D.input (B.state j).1 (B.state j).2).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {m n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (hn : 2 ≤ n) (he : Even n)
    (φ : JetLowFamily Real.pi n)
    (hφ : ∀ t a, ∀ᵐ q ∂(φ t a).spectralMeasure, q ∈ jetAdaptedLowRegion T.native (j+1)) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let g := sourceRGPairing T.native T.shells j
    let V : SourceWord → Raw := fun l n a y => T.signedLatticeReadout j n a y l.get
    let l := List.ofFn e
    let ζ := T.prescription.normalization j
    let s := infraredScale T.native.shell j
    let K := (physicalKernelChart (movingNativeChart T.outer) false).input (B.state j).1 (B.state j).2
    let P := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    ζ ≠ 0 →
    ((c₁ / cΓ) / 2 * (K.normAt κ ρ s).toReal < 1) →
    ((c₁ / cΓ) / 2 * (P.normAt κ ρ s).toReal < 1) →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5) →
    (∑ α, ∑' x, sourceRGRawNormalize ζ (orderedField g (B.sourcePrepared j) l) n α x *
      ∏ t, φ.jetValue t (α t) (x t)) =
    ∑ α, ∑' x, sourceRGRawNormalize ζ (orderedField g V l) n α x *
      ∏ t, φ.jetValue t (α t) (x t) := by
  intro B g V l ζ s K P hζ hKsmall hPsmall hBranch hSelf
  have hl : 0 < l.length := by simp [l]
  have hRows (W) (hW : W ∈ ({B.sourcePrepared j,V} : Set (SourceWord → Raw))) (α) :=
    orderedFieldRoot_testMass_of_jointPositions g W l α φ
      (p8YOrderedField_jointPositions_of_colorInvariant_and_discReserves T j H hs hρ hI l hl α
        hK hV hKsmall hPsmall hζ hBranch hSelf W hW)
  have h := p8YOrderedField_tested_eq_of_colorInvariant_and_rootMass T j H hs hρ hI hK hV
    e hn he φ hφ (fun W hW α => (hRows W hW α).1) (fun W hW α => (hRows W hW α).2)
  simp only [sourceRGRawNormalize, mul_assoc, tsum_mul_left, ← Finset.mul_sum]
  exact congrArg (ζ⁻¹ ^ (n / 2) * ·) h

/-- The multi-source receiving test under the actual incoming disc caps
and the native signed Taylor recurrence. -/
theorem p8YPrepared_multi_tested_succ_of_colorInvariant_and_discReserves
    (hT : T.IsMatched) (j : ℕ) {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ)
    (hI : P8YColorInductionInvariantAt T j κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      (D.input (B.state j).1 (B.state j).2).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {m n : ℕ} (e : Fin (m+2) → CoefficientRgEdge) (hn : 2 ≤ n) (he : Even n)
    (φ : JetLowFamily Real.pi n)
    (hφ : ∀ t a, ∀ᵐ q ∂(φ t a).spectralMeasure, q ∈ jetAdaptedLowRegion T.native (j+1)) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let g := sourceRGPairing T.native T.shells j
    let V : SourceWord → Raw := fun l n a y => T.signedLatticeReadout j n a y l.get
    let l := List.ofFn e
    let ζ := T.prescription.normalization j
    let s := infraredScale T.native.shell j
    let K := (physicalKernelChart (movingNativeChart T.outer) false).input (B.state j).1 (B.state j).2
    let P := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    ζ ≠ 0 →
    ((c₁ / cΓ) / 2 * (K.normAt κ ρ s).toReal < 1) →
    ((c₁ / cΓ) / 2 * (P.normAt κ ρ s).toReal < 1) →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5) →
    (∀ α x, T.signedLatticeReadout (j+1) n α x e =
      sourceRGRawNormalize ζ (orderedField g V l) n α x) →
    (∑ α, ∑' x, B.sourcePrepared (j+1) l n α x * ∏ t, φ.jetValue t (α t) (x t)) =
      ∑ α, ∑' x, T.signedLatticeReadout (j+1) n α x e * ∏ t, φ.jetValue t (α t) (x t)
    := by
  intro B g V l ζ s K P hζ hKsmall hPsmall hBranch hSelf hNative
  have hl : 0 < l.length := by simp [l]
  have hRows (W) (hW : W ∈ ({B.sourcePrepared j,V} : Set (SourceWord → Raw))) (α) :=
    orderedFieldRoot_testMass_of_jointPositions g W l α φ
      (p8YOrderedField_jointPositions_of_colorInvariant_and_discReserves T j H hs hρ hI l hl α
        hK hV hKsmall hPsmall hζ hBranch hSelf W hW)
  exact p8YPrepared_multi_tested_succ_of_colorInvariant_and_rootMass T hT j H hs hρ hI hK hV
    e hn he φ hφ hNative (fun W hW α => (hRows W hW α).1) (fun W hW α => (hRows W hW α).2)

end TiltedIsing.Impl.RG

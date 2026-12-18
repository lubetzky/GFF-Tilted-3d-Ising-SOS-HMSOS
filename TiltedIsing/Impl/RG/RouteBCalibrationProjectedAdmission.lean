-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationOrdinaryAdmission
public import TiltedIsing.Impl.RG.RouteBCalibrationPhysicalEndpoint
public import TiltedIsing.Impl.RG.RouteBCalibrationProjectedContactPrice
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAdmissible
import TiltedIsing.Impl.RG.SelectedPairSourceTranslation

/-! # All-depth admission of the projected physical calibration run -/

public section

open scoped NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Dimers Lozenge Packet3 TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- At the matched member, fit the entire projected physical source table
to the fixed receiving prices. The same scale works at every depth, and may
be further reduced to accommodate the reference run. -/
theorem packet9RouteBProjected_admission_of_ordinaryAdmission
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    {T : Packet8NativeTrajectoryAt hb hx w d} {A : Packet8NativeSelectedMemberAt ν T}
    {ρRef σRef C : ℝ} {J : Packet8StoppedReferenceAt T.native ρRef σRef} (hρRef : 0 < ρRef)
    (S : Packet8NativeSelectedDensityAt A
      (packet7C3ReferenceDensityHistory T.native J.inverse ρRef hρRef J.field_pos) C)
    (hg : |J.inverse T.quarticLimit| < ρRef)
    {a c K : P188.Pos} {r : ℝ≥0} (hCorrected : P188.Corrected T a c K r) (hr : 0 < r)
    {κ b ρ E Cz Cs c₁ cΓ δ : ℝ}
    (hκ : 0 ≤ κ) (hb₀ : 0 < b) (hρ : 0 < ρ) (hE : 0 < E) (hCs : 0 < Cs)
    (hOrd : ∀ j, (packet8NativeRunYPhysical T).withoutSources.Admissible
      κ b ρ E Cz Cs c₁ cΓ 1 δ 0 j) :
    let s := infraredScale T.native.shell 0
    s ≤ 1 → 12 * κ * Real.sqrt s ≤ a.val → b * Real.sqrt s ≤ c.val →
    ∃ scale : ℝ, 0 < scale ∧ scale ≤ 1 ∧ ∀ ell : ℝ, 0 < ell → ell ≤ scale →
      ∀ j, ((packet8NativeRunYPhysical T).withoutLocalMass.routeBAllOrderScale ell).Admissible
        κ b ρ E Cz Cs c₁ cΓ 1 δ 0 j := by
  intro s hs ha hc
  have hCov : PhysicalT2SourceCovariant T.outer.shell.p T.correctedSource :=
    fun shift e n legs positions =>
      packet8NativeCorrectedSource_translate_intrinsic T e n legs positions shift
  obtain ⟨_, hLaw, hSym, hTrans⟩ := packet8NativeRunY_initialAdmissibilityLaws_of_P188_and_covariant
    T a.property c.property K.property hCorrected hCov
  obtain ⟨_, hC, hContact⟩ := packet9RouteBProjected_contactPrice_of_selectedDensity hρRef S hg
  exact ((packet8NativeRunYPhysical T).withoutLocalMass).routeBAllOrder_admission_of_sourceFree
    hCs hC hOrd hLaw hSym hTrans
    (packet9RouteBProjected_allOrderEndpointMass_of_corrected T hCorrected hr hκ hb₀ hρ hE hs ha hc)
    hContact

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end

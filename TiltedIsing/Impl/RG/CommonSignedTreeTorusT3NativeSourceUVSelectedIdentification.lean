-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVScalarIdentification
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionWordBound
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordSubwordMass
import Mathlib.Tactic

/-! # The selected bulk ultraviolet scalar on the bare original positions -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Filter Lozenge Packet3 Weak51
open scoped ENNReal Topology

local instance uvEnvelopeFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- A common correction envelope supplies both the absolute Taylor
coefficient bound and the double-exhaustion convergence on every permutation
of the same labelled word. This leaves only the finite-window scalar
identifications to connect the selected bulk and bare readouts. -/
theorem uvSource_taylor_eq_bare_of_envelope_and_siteLimits
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (torus : RGTorusShape)
    (window : Finset HexVertex → SourceWord → Raw) (B : SourceWord → Raw)
    {s A L : ℝ} (hA : 0 < A) (hL : 0 < L)
    (bare outer : Finset HexVertex → ℂ) (b : ℂ) :
    let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
    let U : SourceWord → Raw := fun
      | [] => T.outerInput.value
      | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f,fs)
    let word (τ : Equiv.Perm (Fin (m+1))) := List.ofFn (Subtype.val ∘ e ∘ τ)
    let cutRow τ (W : Finset HexVertex × Finset Pt) :=
      ∑' i, bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict W.2 (window W.1)) (word τ) i
    AllWordPlanarEnvelopeAt g B s A L →
    (∀ W w n a z, ‖window W w n a z‖ ≤ ‖B w n a z‖) →
    (∀ w n a z, ‖U w n a z‖ ≤ ‖B w n a z‖) →
    (∀ w n a z, Tendsto (fun W => window W w n a z) atTop (𝓝 (U w n a z))) →
    Tendsto bare atTop (𝓝 b) →
    Tendsto outer atTop
      (𝓝 (coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource T.bulk E) e)) →
    (∀ τ, ∀ᶠ W in atTop, Tendsto (fun V => cutRow τ (W,V)) atTop (𝓝 (bare W - outer W))) →
    coefficientRgSourceTaylorReadout (T.uvSource (E := E)) e = b := by
  intro g U word cutRow hMass hWindow hDom hLim hBare hOuter hSite
  let C := max 1 A * L
  have hC : 0 < C := mul_pos (hA.trans_le (le_max_right 1 A)) hL
  have hCorr {j : ℕ} (hj : 0 < j) (es : Fin j → CoefficientRgEdge) :
      ‖connectedScalar g U (List.ofFn es)‖ ≤ C^j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    refine (physicalT3_nativeUV_connectedScalar_le_of_correctionEnvelope hMass hDom torus es).trans ?_
    unfold C
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ((le_max_right 1 A).trans ?_) (pow_nonneg hL.le _)
    simpa only [pow_one] using pow_le_pow_right₀ (le_max_left 1 A) (show 1 ≤ k+1 by omega)
  have hRows τ : Tendsto (cutRow τ) (atTop ×ˢ atTop) (𝓝 (connectedScalar g U (word τ))) := by
    have hne : word τ ≠ [] := by simp [word]
    have hAbs := allWord_vacuumRows_summable_of_planarEnvelope hMass
      (fun _ _ _ _ => le_rfl) torus (word τ) hne
    exact physicalT3_nativeUV_correctionScalar_tendsto_of_outerEnvelope g window U B
      hWindow hDom hLim (word τ) hne hAbs
  exact T.uvSource_taylor_eq_bare_of_scalarExhaustions σ hσ hMarked hC hCorr e
    bare outer cutRow b hBare hOuter hSite hRows

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarSuccessorReadout
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningAllocations
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction

/-! # Planar successor readout on the matched native trajectory -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Transfer Lozenge
open scoped ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The normalized successor of the native two-input planar recursion has
its signed connected-order expansion on the full retained position fibre. -/
theorem runningSource_planarWord_succ_eq_orderSum_of_pinned_norm_and_ordinaryWickBudget
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {n m : ℕ}
    (e : Fin m → ℤ × ℤ) (hm : 0 < m) (θ : AddChar (ℤ × ℤ) ℂ)
    (hθ : ∀ y, ‖θ y‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hShell : SourceRGShellBounds T.native j (κ + c) c₁ cΓ (T.shells j))
    (hζ : T.prescription.normalization j ≠ 0)
    (α : Fin (n + 2) → JetLeg) (q : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ)
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E) (R : NNReal) :
    let s := infraredScale T.native.shell j
    let ζ := T.prescription.normalization j
    let τ := finiteVolumeBBFFlavorTwist T.native.shell.p θ
    let G := finiteVolumeBBFLiftedUnitPairing T.native τ (T.shells j) s cg
    let C := sourceRGPairing T.native T.shells j
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
    let M := planarSourcedJetRowNorm e (fun f => δ j A (f + 2)) 2 (κ + c) ρ s
    let Y := HmsosSampledShellPositionLifts Γ q
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase (v : Y) := ∏ i, χ (α i) (v.val i)
    let row (r : ℕ) (v : Y) := (ζ⁻¹ ^ ((n + 2) / 2) * phase v) *
      (hmsosSampledShell_planarRawOrder C (T.runningSourceInput j E A) r (n + 2) α v.val -
        hmsosSampledShell_planarRawOrder C V.value r (n + 2) α v.val)
    V.FiniteAt (κ + c) ρ s → M < ⊤ →
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    (c₁ / cg) * (V.normAt (κ + c) ρ s).toReal + (s ^ 2 * P) * M.toReal ≤ 1 →
    SourceRGOrdinaryWickWordBudget C (T.runningSourceInput j E) ρ s ζ R →
    (∑' v : Y, phase v * δ (j + 1) A (n + 2) α v.val) = ∑' r, ∑' v : Y, row r v := by
  intro s ζ τ G C V δ M Y χ phase row hV hM hPoint hReserve hSmall hWick
  have hSum : Summable (fun p : Y × ℕ => ‖row p.2 p.1‖) :=
    sourcedPlanarWord_order_summable_of_pinned_norm_and_ordinaryWickBudget Γ e hm T.native j
      (T.shells j) θ hθ κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hShell ζ hζ V (δ j A)
      α q (T.runningSourceInput j E) (T.runningSourceInput_zero j E) R hV hM hPoint hReserve hSmall hWick
  exact sourcedPlanarWord_succ_eq_orderSum_of_positionLifts T.native T.shells T.prescription T.compensated
    T.sourceField (T.sourceField_zero E) j A Γ τ
    hζ hρ R (n + 2) α q hWick hSum

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarNativeSuccessor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternating
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarProjectedNativeSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarNativeExterior
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarLiftPeriodization
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarRawAlternation

/-! # Full signed planar chart readout on the native source history -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Transfer Lozenge
open scoped ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The signed full chart at an even degree decodes to the actual
periodized planar successor with the absolute leg gauge restored. -/
theorem runningSource_planarChartSum_read_eq_gaugedSucc_of_pinned_norm_and_ordinaryWickBudget
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {n m : ℕ}
    (e : Fin m → ℤ × ℤ) (hm : 0 < m) (θ : AddChar (ℤ × ℤ) ℂ)
    (hθ : ∀ y, ‖θ y‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hShell : SourceRGShellBounds T.native j (κ + c) c₁ cΓ (T.shells j))
    (hζ : T.prescription.normalization j ≠ 0)
    (hn : Even (n + 2)) (α : Fin (n + 2) → JetLeg) (q : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ)
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E) (R : NNReal) :
    let s := infraredScale T.native.shell j
    let ζ := T.prescription.normalization j
    let τ := finiteVolumeBBFFlavorTwist T.native.shell.p θ
    let G := finiteVolumeBBFLiftedUnitPairing T.native τ (T.shells j) s cg
    let C := sourceRGPairing T.native T.shells j
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
    let M := planarSourcedJetRowNorm e (fun f => δ j A (f + 2)) 2 (κ + c) ρ s
    let U (r : ℕ) := ∑' dg : Fin (r + 1) → ℕ,
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        periodizedSourcedBBFColorChartSum Γ e T.native j (T.shells j) θ κ ρ cg hρ ζ V
          (fun f => δ j A (f + 2)) m dg a
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
    let EQ := fun i => (e i : (ℤ × ℤ) ⧸ Γ)
    V.FiniteAt (κ + c) ρ s → M < ⊤ →
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    (c₁ / cg) * (V.normAt (κ + c) ρ s).toReal + (s ^ 2 * P) * M.toReal ≤ 1 →
    SourceRGOrdinaryWickWordBudget C (T.runningSourceInput j E) ρ s ζ R →
    sourcedJetChartDecode Γ EQ 2 κ ρ (s / 2)
      (sourcedJetChartAlternating Γ EQ 2 κ ρ (s / 2) hρ (half_pos hs) (∑' r, U r)) n α q =
      (∏ i, χ (α i) (infraredTorusImageEquiv Γ (q i, 0))) *
        planarSourcedPeriodization Γ (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype)
          (fun f => δ (j + 1) A (f + 2)) n α q := by
  classical
  intro s ζ τ G C V δ M U χ hs EQ hV hM hPoint hReserve hSmall hWick
  have h := T.runningSource_planarChartSum_read_eq_succ_of_pinned_norm_and_ordinaryWickBudget
    j Γ e hm θ hθ κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hShell hζ hn α q A R
    hV hM hPoint hReserve hSmall hWick
  let K (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ) :=
    ∑' v : HmsosSampledShellPositionLifts Γ x,
      (∏ i, χ (a i) (v.val i)) * δ (j + 1) A (n + 2) a v.val
  refine h.trans ((jetKernelOneStepAlternating_eq_of_perm K α q fun π => ?_).trans ?_)
  · exact sourcedLift_tsum_comp_of_exterior Γ (fun l y => χ l y) (δ (j + 1) A (n + 2)) α q π
      (fun z => T.sourceFieldDifference_comp (j + 1) A α z π)
  · exact sourcedLift_tsum_eq_gaugedPeriodization Γ (fun i => χ (α i))
      (δ (j + 1) A (n + 2) α) q

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalMatrixReceiver
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPricedBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalActivityScale
import Mathlib.Tactic

/-! # Order and degree budget for the gauged principal matrix rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51 Filter PhysicalT3Successor
open scoped Classical ENNReal

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

variable {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
  {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b : ℝ} {P : VacuumPacketOneMember W support s b} {β : ℝ}

/-- The order-degree sum on the principal matrix-inverse section, at
half-scale and with the consumer's quarter-systole decay. The priced
hypotheses are on the same finite covariance as the receiver. -/
theorem uvSectionS8PrincipalGaugedMatrix_jointBudget_of_patchPrices
    (d : UVSectionS8PhysicalDatum F P β) (t : Window)
    (w : LiquidHoneycombWeights) (r : ℝ) (hr : 0 < r) (hangle : r ≤ liquidRootAngle₁ w / 4)
    (hcut : (P.cut d.i).cutoff = firstParametersCutoff w r hr hangle)
    (chart : ∀ p : TorusFirstTreesInput d.T ∅, Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    {η M v sMax a u ρ pinCap act Cd cd b' κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ (sourceFastSetup (P.fast d.i) d.y).s0.val Ci Cg)
    (hb : 0 ≤ b') (hExt : b' ≤ P.C.externalExponent)
    (hrate : 2*b' ≤ κ * Real.sqrt (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ 1 / 2)
    (hscale : s.val / 2 ≤ (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hgap : 2 * a * Real.sqrt (s.val / 2) < b')
    (hη : 0 < η) (hM : 0 ≤ M) (hv : 0 < v) (hMax : s.val / 2 ≤ sMax)
    (ha : 0 ≤ a) (hu : 0 < u) (hρ : 0 < ρ)
    (hact : 0 ≤ act) (hCd : 0 ≤ Cd) (δ L : ℝ≥0∞)
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass d.Q d.hT w d.G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w d.G.twist).det‖ ≠ 0) :
    let sc := s.val / 2
    let C := (uvSectionS8PrincipalMatrixData d t).1
    let receive := uvSectionS8PrincipalGaugedMatrixReceiver d t
    let V := uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)
    let S := uvFieldPlanarSectionSites d.sites t.1
    let hRoot : 0 ∈ S := by simp [S, uvFieldPlanarSectionSites]
    let cap := 2 * Fintype.card JetLeg * P.C.externalMass
    let K := 4 * Real.exp 4
    (2 * (cap * Real.exp (a * Real.sqrt sc) *
        ∑' z : Pt, Real.exp (-(b' - 2 * a * Real.sqrt sc) *
          Real.sqrt (firstIntegrationLatticeLength z)))) ≤ pinCap →
    (∀ k P' (h : UVNativeTupleHistory (k := k) P'),
      ⟨h.assign (n := 1) (fun _ => 0), rfl⟩ ∈ uvFieldLongPrincipalHistories k V →
      uvPrincipalAllocatedPatchPrice (E := ∅) C chart w d.G.twist η M (h.assign (n := 1) (fun _ => 0))) →
    (∀ x, (∑' y, ENNReal.ofReal K * (2 * vacuumTorusSelectedSupportLine d.T (a * Real.sqrt sc) C x y)) ≤ L) →
    (∀ x, (∑' p : TorusFirstTreesInput d.T ∅, if x ∈ torusFirstTreesInputSupport p then
      (ENNReal.ofReal (Real.exp ((ρ * Real.sqrt sc * cap * K) *
        (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
        (ENNReal.ofReal (Real.exp (a^2*sMax/(2*u)) * Real.exp (u * vacuumTorusInputSize p)) *
          ENNReal.ofReal (uvUnaryTorusPatchActivity d.Q d.hT w d.G.twist η M chart p))) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    δ ≤ ENNReal.ofReal (act * coefficientRgMovingScale Cd cd β) →
    4 * (L * δ / ENNReal.ofReal v) ≤ (2 : ℝ≥0∞)⁻¹ →
    ∃ B : ℕ → ℕ → ℝ≥0∞,
      (∀ k n, (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Pt ⧸ Γ[d.T],
        ENNReal.ofReal (finiteVolumeJetChartWeight Γ[d.T] 0 ρ sc ⟨n, α, q⟩ *
          (match k with
          | 0 => 0
          | k+1 => if Even (n+2) then uvFieldLongPrincipalImageMass F β d.ξ d.hT (P.cut d.i)
              d.G.twist C (k := k) V ⟨n, α, q⟩ S hRoot receive (uvSectionFieldLength F d.hT 0)
            else 0))) ≤ B k n) ∧
      (∑' k, ∑' n, B k n) ≤ ENNReal.ofReal
        ((sc⁻¹ ^ 2 * cap⁻¹ * (2 * act * pinCap)) * coefficientRgMovingScale Cd cd β *
          Real.exp (-a * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))) := by
  intro sc C receive V S hRoot cap K hpinCap hpatch hline hsite hδ hhalf
  obtain ⟨hrow, hpin⟩ := uvSectionS8PrincipalGaugedMatrixReceiver_mass_of_rate
    d t H ha hb hExt hrate hsmall hscale hgap
  have hpin' := hpin.trans hpinCap
  have hs : 0 < sc := half_pos s.property
  have hcard : 0 < Fintype.card JetLeg := Fintype.card_pos_iff.mpr ⟨(0, JetMultiIndex.zero)⟩
  have hcap : 0 < cap := by dsimp [cap]; positivity [P.C.externalMass_pos]
  have hδ₀ : 0 ≤ coefficientRgMovingScale Cd cd β := by
    unfold coefficientRgMovingScale
    positivity
  have hprof := uvPrincipal_rootedActivity_normalize hact hδ₀ hδ (ENNReal.ofReal_le_ofReal hpin') hhalf
  obtain ⟨B, hB, hsum⟩ := uvFieldLongPrincipal_jointBudget_of_patchPrices d.Q d.hT (P.cut d.i) w
    r hr hangle hcut d.G C chart V S hRoot receive hη hM hv hs hMax ha hu hρ hcap.le hcap le_rfl
    δ L _ hdet hpatch hline hsite hrow hprof
  refine ⟨B, hB, hsum.trans_eq ?_⟩
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3

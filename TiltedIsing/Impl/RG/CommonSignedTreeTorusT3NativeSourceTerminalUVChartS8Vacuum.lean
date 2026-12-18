-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedVacuum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedEmptyVacuum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVChartReserve
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Topology

/-- The S-8 selector retains the cutoff-zero free determinant cap on
the very frame used in its receiving windows. -/
theorem S8SelectorPoint.uvJetFactor_zero_ne
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {Nseed : ℕ} {β : ℝ} (p : S8SelectorPoint S Nseed β) (a : Fin p.G.modes) :
    physicalTorusUVJetFactor p.G p.frame (S.P.O p.i p.y) 0 a ≠ 0 := by
  obtain ⟨hβ, ξ, i, y, hy, sites, T, hT, hN, hShape, G, hTwist, frame, hf, hm, m, ix⟩ := p
  dsimp only at hf hm ⊢
  cases frame with
  | mk family member discarded order J q scale hScale =>
    change family = S.P.fast i at hf
    subst family
    change member = y at hm
    subst member
    let frame : LastModeMovingCoordinates T G.twist :=
      ⟨S.P.fast i, y, discarded, order, J, q, scale, hScale⟩
    exact (Classical.choose_spec
      (physicalTorusUVJetFactors_of_supportBound S.support.val S.support.property)).2
      G frame i.val (S.P.O i y) rfl (S.P.support_eq i).le
      S.longNativeChartCaps.2 (S.P.chart i y) 0 a

/-- Absolute cutoff-zero vacuum orders on the same S-8 point. One nonempty
support supplies the estimate at zero, which transfers to the empty support
at every nonzero value of the already selected receiving radius. -/
theorem S8SelectorPoint.emptyVacuumOrders_of_selectedScale
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (S : S8Selection F W) :
    ∃ cap > 0, S.s.val ≤ cap → ∀ᶠ β : ℝ in atTop, ∃ N : ℕ,
    ∀ (Nseed : ℕ) (p : S8SelectorPoint S Nseed β), N ≤ p.T.scale →
    ∀ (E : Finset CoefficientRgEdge), E.Nonempty →
    ∀ r : ℝ, r ≠ 0 →
      Summable (fun k => ‖physicalTorusUVSiteLogOrder (F.D.slice β) β p.ξ.val p.hT p.G
        p.frame (S.P.O p.i p.y) (S.P.cut p.i) r p.G.sites
        (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0 k‖) := by
  obtain ⟨cap, hcap, hOrders⟩ := physicalT3_nativeUV_cutoffZeroDiscMass_on_alignedMember_of_cap
    F W hL hP S.support.property
  refine ⟨cap, hcap, ?_⟩
  intro hScale
  obtain ⟨Cmin, hCmin, hOrders⟩ := hOrders S.P hScale
  filter_upwards [hOrders] with β hOrders
  by_cases hb : β ∈ (F.D.slice β).betaRange
  · obtain ⟨N, hAt⟩ := hOrders hb
    refine ⟨N, ?_⟩
    intro Nseed p hN E hE r hr
    have hξ := coefficientRgSlopeMemSlice F.range p.ξ.property β
    let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hb p.ξ.val hξ)
    obtain ⟨B, _, hVac⟩ := hAt p.ξ.val hξ Q p.i p.T p.hT hN p.G p.unit.1
      p.unit.2.1 p.unit.2.2 p.frame p.hf r hr p.y p.member_eq E hE Cmin le_rfl
    exact (physicalT3_nativeUV_emptyDiscMass_of_zeroAmplitude (F.D.slice β) β p.ξ.val p.hT p.G
      p.frame (S.P.O p.i p.y) (S.P.cut p.i) r E B
      (hVac 0 (by rw [norm_zero]; positivity)) 0).1
  · exact ⟨0, fun _ p => (hb p.hβ).elim⟩

end TiltedIsing.Impl.RG.Packet3

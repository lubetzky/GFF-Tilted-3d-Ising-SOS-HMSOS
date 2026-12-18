-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarLiftDifference
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarEmitterOrder
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarUnitMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarRowMass

/-! # Weighted short comparison on the original alternating charts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

private theorem sign_external_recast {n k l : ℕ}
    (hn : n = k) (hp : n = l) (he : k = l) (A : Fin k ≃ Fin l) :
    Equiv.Perm.sign (((finCongr hn).trans A).trans (finCongr hp).symm) =
      Equiv.Perm.sign (A.trans (finCongr he.symm)) := by
  subst k l
  rfl

/-- Charge the signed short scalar mass one receiving price per slot
on the same lifted word used by the two chart readouts. -/
theorem physicalT3_uvAllocatedAlternating_sub_norm_of_signedLiftMass
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart S.family S.member O)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    (ho : ∀ q, (o q : HexCoord ⧸ rgPeriodLattice T.basis) = q)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hslow : ∀ i ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid),
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    {E : Finset CoefficientRgEdge} {k m n d l : ℕ} {word : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T word k d) (u : a.Lifts hT)
    (U : VacuumPlanarTuple T (Subtype.val ∘ word) a.1)
    (hU : U = (a.planarLiftEquiv hT u).val.val)
    (hn : n+2 = physicalT3OuterEmittedDegree a.outer)
    (src : Fin l → HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (κ ρ s R : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    let L := firstTreeInputSlotLabel (physicalTorusOuterWords a.outer.1)
    let role := firstTreeChoiceRole (fun j => (L j).2 != 0) a.outer.2.1.val
    let es := firstTreeRoleExternalSlot role a.outer.2.1.property
    let site i := a.liftedSlot hT u (es i)
    let x i := site (Fin.cast hn i)
    let gauge i := if (L (es i)).2 = 0 then torusFirstTreesBlackSiteGauge G.twist (site i)
      else torusFirstTreesWhiteSiteGauge G.twist (site i)
    let b := physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist
      (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0) word a.outer a.1
    let Γ := torusFirstStepModePeriodLattice T
    let alt := sourcedJetChartAlternating Γ src 2 κ ρ s hρ hs
    let g (f : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p f)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) f q)
    (∀ f, firstStepTorusWeightedNorm Γ (κ * Real.sqrt s)
      (torusFirstStepMovingPeriodicRow T G.twist (g f)) ≤ R) →
    ∀ (h : UVPlaneFastTupleHistory U.val.1) (hp : n+2 = h.degree),
      let P := vacuumBarePlanarWords U.val.1
      let Lp := firstTreeInputSlotLabel P
      let p := firstTreeChoiceRole (fun j => !(Lp j).2) h.1.val
      let ep := firstTreeRoleExternalSlot p h.1.property
      ∀ (F : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords a.outer.1))) ≃
        Fin (Fintype.card (FirstTreeInputSlot P)))
        (A : Fin (physicalT3OuterEmittedDegree a.outer) ≃ Fin h.degree),
      (∀ j, F (es j) = ep (A j)) →
      (∀ j, Lp (F j) = (a.liftedSlot hT u j, decide ((L j).2 = 0))) →
      let he := hn.symm.trans hp
      let c := (Equiv.Perm.sign (A.trans (finCongr he.symm)) : ℂ) *
        physicalFieldBarePlanarBBFFactor D β ξ cut.cutoff.weights
          G S O (r := k) (m := m) (Subtype.val ∘ word) a.1 U h
      ∀ {I : Type*} (mark : I → ℂ), Summable (fun i => ‖mark i‖) →
        HasSum mark (b * (∏ i, gauge i) - c) →
        ‖alt (physicalT3_uvAllocatedSmoothChart D β ξ hT G S O cut r o word
          a.outer a.1 hn src κ ρ s hρ hs) -
          alt (physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights
            G S O (r := k) (m := m) (Subtype.val ∘ word) a.1 U h hp src κ ρ s hρ hs)‖ ≤
          (∑' i, ‖mark i‖) *
            (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
              (Sum.elim src (fun i => (torusFirstStepModeCoordinates (x i) : HexCoord ⧸ Γ))))) *
              (2 * R * ρ * Real.sqrt s)^(n+2) / s^2) := by
  subst U
  intro L role es site x gauge b Γ alt g hg h hp P Lp p₀ ep F A hA hF he c I mark hAbs hSum
  let π : Equiv.Perm (Fin (n+2)) := ((finCongr hn).trans A).trans (finCongr hp).symm
  have hSlot := physicalT3_uvPlanarEmitterOrder_of_liftSlots hT a u h hn hp F A hA hF
  have hsign : Equiv.Perm.sign π = Equiv.Perm.sign (A.trans (finCongr he.symm)) :=
    sign_external_recast hn hp he A
  have hSum' := hSum
  change HasSum mark (b * (∏ i, gauge i) -
    (Equiv.Perm.sign (A.trans (finCongr he.symm)) : ℂ) *
      physicalFieldBarePlanarBBFFactor D β ξ cut.cutoff.weights G S O
        (Subtype.val ∘ word) a.1 ((a.planarLiftEquiv hT u).val.val) h) at hSum'
  rw [← hsign] at hSum'
  let colour i := (L (es (Fin.cast hn i))).2
  let p i : HexVertex := (x i, decide (colour i = 0))
  let e := π.trans (finCongr hp)
  have hUnit : ∏ i, ‖physicalFieldBarePlanarSiteUnit G (p i)‖ = 1 := by
    calc
      _ = ∏ i, ‖physicalFieldBarePlanarSiteUnit G (h.emitter (e i)).2‖ :=
        Finset.prod_congr rfl (fun i _ =>
          congrArg (fun q => ‖physicalFieldBarePlanarSiteUnit G q‖) (hSlot i).symm)
      _ = ∏ i, ‖physicalFieldBarePlanarSiteUnit G (h.emitter i).2‖ :=
        e.prod_comp (fun i => ‖physicalFieldBarePlanarSiteUnit G (h.emitter i).2‖)
      _ = 1 := physicalFieldBarePlanarSiteUnit_prod_norm G h
  have hRecv := physicalFieldBarePlanarLiftWord_unit_norm_le G S O hO p hUnit src
    (fun i => physicalT3UVSlotLabels (colour i)) hκ hρ hs hg
  exact (physicalT3_uvAllocatedAlternating_sub_norm_of_signedLiftScalar β ξ hT G S O cut r hr o ho
    hsep hslow a u hn src κ ρ s hρ hs π h hp hSlot mark hAbs hSum').trans
      (mul_le_mul_of_nonneg_left hRecv (tsum_nonneg fun _ => norm_nonneg _))

end TiltedIsing.Impl.RG.Packet3

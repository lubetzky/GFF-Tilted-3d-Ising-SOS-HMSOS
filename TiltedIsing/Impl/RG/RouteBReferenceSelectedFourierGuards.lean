-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePreparedNeutralFlavour
public import TiltedIsing.Impl.RG.RouteBReferenceCompactDiagonal
import TiltedIsing.Impl.RG.RouteBReferenceLatticeLineMass
import TiltedIsing.Impl.RG.RouteBReferenceLowOrderAgreement

/-! # The selected reference singleton restore and lattice line mass -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

private theorem pinnedReferenceOrders_eq (D : AdaptedInfraredCutoffData)
    {F V : RouteBReferenceOrders} (hF : F.PinnedViaUV D) (hV : V.PinnedViaUV D) : F = V := by
  funext f m hf χ α r
  apply VectorMeasure.ext
  intro E _
  exact tendsto_nhds_unique ((hF f m hf χ α r).2 E).2 ((hV f m hf χ α r).2 E).2

/-- The compact all-order UV limits pin the reference data on the selected
chart. The singleton restoration and the absolute line mass therefore hold on
the same sign-corrected primitive prefix used by the allocation. -/
theorem packet9RouteB_selectedFourierGuards_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {x : ℝ // 0 < x}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (band : ℝ), 0 < band → 2*band < Real.pi → ∃ δ > 0,
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
        let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
        (∀ j e t u, Q.source (j+1) e t u =
          (1 + (Q.history (j+1)).2)⁻¹ * Q.bilinearRead j e t u) ∧
        ∀ j (a b : JetLeg), Summable fun x : Pt =>
          ‖(sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)).value
            (a,x) (b,0)‖ := by
  obtain ⟨S,hS,H⟩ := routeBRestoredInitialOrdinaryQuartic_diagonal_withAllUV_on_compact_of_proposition10
    support hsupport hPrinted
  refine ⟨S,hS,?_⟩
  intro W b s P hs band hband hπ
  obtain ⟨δ,hδ,_,_,C,_,V,hAt⟩ := H P hs 1 band one_pos hband hπ
  refine ⟨δ,hδ,?_⟩
  intro i g hg A D F hfin c hF Z Q
  let hw := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  let F₀ := V ⟨_,hw⟩
  have hActual := hAt i hw
  have hFF : F = F₀ := pinnedReferenceOrders_eq D hF hActual.1
  subst F
  obtain ⟨hfin',_,_,_,hBounds,_,_,_,hRestore⟩ := hActual.2 g hg (-c)
  refine ⟨?_,?_⟩
  · intro j e t u
    let X := (packet9RouteBReferenceAllOrderRun A band g (-c) F₀ hfin).toPrimitive
    have hQ : Q = X := congrArg Item5PrescribedExpansion.toPrimitive
      (packet9RouteBReferenceAllOrderRun_negatedContacts A band g c F₀ hfin)
    rw [hQ]
    have hRead := packet9RouteBReferenceAllOrderRun_bilinearRead A band g (-c) F₀ hfin' j e t u
    change X.bilinearRead j e t u = _ at hRead
    rw [hRead]
    exact hRestore j e t u
  · intro j a b
    exact packet9RouteB_referenceShellLine_summable_of_bounds D j _ (hBounds j) a b

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

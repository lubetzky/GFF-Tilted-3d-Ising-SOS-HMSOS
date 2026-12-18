-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedFixedPrice
public import TiltedIsing.Impl.RG.RouteBReferenceSingletonAtomFourier
import TiltedIsing.Impl.RG.RouteBReferenceSelectedFourierGuards
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMarkedPreparation
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceProjected
import all TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalTrimScaling
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2EmittedDomination

/-! # The selected singleton bilinear on the outgoing Fourier band -/

public section

open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 Packet3.PhysicalT3Successor

/-- On the selected prefix, the subtraction and the prescribed
singleton contact cancel in the field-pinned Fourier readout. The
outgoing field divisor remains on the full untrimmed bilinear. -/
theorem packet9RouteB_selectedSingletonFourier_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ band : ℝ, 0 < band → 2*band < Real.pi →
      ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
        let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
        ∀ (j : ℕ) (col : Fin 3) (α : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ) (η : ℝ × ℝ),
          let slots := nativeUVC3LatticeSlots 2 1 (by decide)
          let e : CoefficientRgEdge := (0,col)
          let H := bilinear e (orderedField (Q.paired j) (Q.sourcePrepared j) [e])
          let row (K : SourceWord → Raw) (y : (Fin 2 → JetMultiIndex) × RGAnchoredPositionTuple 2) :=
            let x := y.2.val ∘ slots.symm
            let e' : CoefficientRgEdge := (selectedPatchFourierCoord (x (.inr 0)), col)
            K [e'] 2 (fun l => (α l,y.1 l)) (x ∘ Sum.inl) *
              (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
              o4WardSamplingPhase η (rgIntegerDisplacement (x (.inr 0)))
          (∑ l, referenceFlavorCharge (α l)) = 0 →
          (∀ l, momentumNorm (D.A (p l)) < 2 * infraredScale D.shell (j+1)) →
          InfraredReciprocalMomentum ((∑ l, infraredPhysicalMomenta D.shell.p α p l) + η) →
          HasSum (row (orderedField (Q.paired j) (Q.sourcePrepared j))) (sourceBilinearSymbol α (H α) p) ∧
          HasSum (row (Q.sourcePrepared (j+1)))
            ((1 + (Q.history (j+1)).2)⁻¹ * sourceBilinearSymbol α (H α) p) := by
  obtain ⟨S₁,hS₁,H₁⟩ := packet9RouteB_selectedFixedPriceSectors_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂,hS₂,H₂⟩ := packet9RouteB_selectedFourierGuards_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂,lt_min hS₁ hS₂,?_⟩
  intro W b s P hs band hband hπ
  obtain ⟨κ,ρ,Ci,Cg,Cp,x,δ₁,hκ,hρ,hCi,hCg,_,hδ₁,hGram,hSmall,hSectors⟩ :=
    H₁ P (hs.trans (min_le_left ..)) band hband hπ
  obtain ⟨δ₂,hδ₂,hGuard⟩ := H₂ P (hs.trans (min_le_right ..)) band hband hπ
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro i g hg A D F hfin c hF Z Q j col α p η slots e H row hCharge hp hRec
  have hAt := hSectors i g (hg.trans_le (min_le_left ..)) F hfin c hF
  obtain ⟨⟨G⟩,hCov,hSector,hOrd,_⟩ := hAt j
  obtain ⟨_,hNextCov,hNextSector,_,_⟩ := hAt (j+1)
  let B := Q.sourcePrepared j
  let V := orderedField (Q.paired j) B
  let colors : Fin 1 → Fin 3 := fun _ => col
  have hRoot := physicalT3_emittedEnvelope_summable_of_degreeReserve G hCi.le hCg hρ
    hGram hSmall B hCov.norm_translate (fun _ => hSector) hOrd colors
  have hW := (physicalT2_orderedField_mass_of_envelope G hρ
    (show 0 < 11*ρ/15 by positivity) B B hCov.norm_translate hSector
    (fun _ _ _ _ => le_rfl) colors hRoot).2.1
  have hScale (l : ℕ) : 0 < infraredScale D.shell l :=
    div_pos D.shell.dStar.property (by positivity)
  have hIn : sourceBilinearMass κ (infraredScale D.shell j) H < ⊤ :=
    singletonBilinear_mass_finite_of_sector V (hCov.orderedField _) col (by positivity) (hScale j) hW
  have hOut := singletonBilinear_mass_finite_of_sector (Q.sourcePrepared (j+1))
    hNextCov col hρ (hScale (j+1)) (hNextSector colors)
  let L := bilinear e (Q.sourcePrepared (j+1) [e])
  have hAbs (l : ℕ) (K : SourceBilinearKernel)
      (h : sourceBilinearMass κ (infraredScale D.shell l) K < ⊤)
      (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) : Summable (fun y => ‖K a m y‖) := by
    rw [sourceBilinearMass_eq_sum] at h
    have hRow : sectorMass κ (infraredScale D.shell l) (K a) < ⊤ :=
      (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a)).trans_lt h
    exact sector_summable (hScale l) hκ.le _ hRow m
  obtain ⟨u,π,hπLabel⟩ := referenceQuadraticLabels_cases α hCharge
  let a := jetQuadraticLabels u
  let q := p ∘ π.symm
  have hα : α = a ∘ π := hπLabel
  have hp' : p = q ∘ π := by funext l; simp [q, Function.comp_apply]
  have hMom : (∑ l, infraredPhysicalMomenta D.shell.p a q l) =
      ∑ l, infraredPhysicalMomenta D.shell.p α p l := by
    rw [← Equiv.sum_comp π (infraredPhysicalMomenta D.shell.p a q)]
    exact Finset.sum_congr rfl fun l _ => by
      rw [hα, hp']
      rfl
  have hRec' : InfraredReciprocalMomentum ((∑ l, infraredPhysicalMomenta D.shell.p a q l) + η) := by
    rwa [hMom]
  have hRestore := (hGuard i g (hg.trans_le (min_le_right ..)) F hfin c hF).1 j e u u
  change Q.source (j+1) e u u = (1 + (Q.history (j+1)).2)⁻¹ * Q.bilinearRead j e u u at hRestore
  have hAlt := (packet9RouteBReference_singletonBilinears_alternating A band g c F hfin j e).2
  have hAltNext := (packet9RouteBReference_singletonBilinears_alternating A band g c F hfin (j+1) e).1
  have hSum := packet9RouteB_sourcePrepared_singleton_hasSum_of_f54Mass A Q j col u u q η hκ
    hNextCov hAlt hIn hOut (fun l =>
      (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D (j+1) (q l) (hp (π.symm l))).le) hRec'
  rw [hRestore, sub_self, add_zero] at hSum
  have hCanonical : sourceBilinearSymbol a (L a) q =
      (1 + (Q.history (j+1)).2)⁻¹ * sourceBilinearSymbol a (H a) q :=
    (packet9RouteB_singletonAnchored_hasSum_symbol_of_abs (Q.sourcePrepared (j+1))
      hNextCov col a q η hRec' (hAbs (j+1) L hOut a)).unique hSum
  have hValue : sourceBilinearSymbol α (L α) p =
      (1 + (Q.history (j+1)).2)⁻¹ * sourceBilinearSymbol α (H α) p := by
    rw [hα, hp', sourceBilinearSymbol_permute_of_alternating L hAltNext,
      sourceBilinearSymbol_permute_of_alternating H hAlt, hCanonical]
    exact mul_left_comm _ _ _
  refine ⟨packet9RouteB_singletonAnchored_hasSum_symbol_of_abs V (hCov.orderedField _)
    col α p η hRec (hAbs j H hIn α),?_⟩
  rw [← hValue]
  exact packet9RouteB_singletonAnchored_hasSum_symbol_of_abs (Q.sourcePrepared (j+1))
    hNextCov col α p η hRec (hAbs (j+1) L hOut α)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

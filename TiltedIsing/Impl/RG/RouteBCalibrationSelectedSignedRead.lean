-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedLocalizedIncoming
public import TiltedIsing.Impl.RG.RouteBReferenceSignedAllocationReadout
import TiltedIsing.Impl.RG.RouteBReferenceSelectedFourierGuards

/-! # Canonical reference signed allocation from the selected Fourier read -/

public section

open MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The localized incoming Fourier identity and the receiver successor laws
on one plane trace, with common receiving prices and one ordinary trace. -/
@[expose] def Packet9RouteBCalibrationIncomingTrace
    (D : AdaptedInfraredCutoffData) (g band : ℝ) (M : ℕ)
    (L : ℕ → SourceWord → Raw) (T : State) : Prop :=
  ∃ κ > (0 : ℝ), ∃ ρ ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∃ Uord : State, ∀ j,
    Packet9RouteBPreparedIncomingOnBand D j band M (L j)
      (routeBReceiverAlternated (prepared D g j (T j))) ∧
    RouteBReceiverLocalizedAt D g κ ρ C M T Uord j

/-- On the very plane state supplied, the selected all-order
reference run reads the tested signed occurrence sum. The lattice line
and BBF sums come from the fixed-price estimates on the same prefix. -/
theorem packet9RouteB_selectedSignedRead_of_incomingOnBand
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hIncomingOnBand : Packet9RouteBSelectedLocalizedIncoming support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ band : ℝ, 0 < band → 2 * band < Real.pi → ∃ δ > 0,
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        let A := movingNativeChart (P.O i.1 i.2)
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        let X := packet9RouteBReferenceAllOrderRun A band g c F hfin
        let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
        let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
        ∀ m : ℕ, 3 ≤ m+1 → ∃ T : State,
        (T 0 = packet9RouteBReferencePlaneSeed D g c F hfin ∧
          Packet9RouteBCalibrationIncomingTrace D g band (m+1) Q.sourcePrepared T) ∧
        ∀ (ε R : ℝ) (S : ℕ × ℕ → ℝ), ∃ k₀ : ℕ+,
        ∀ (a : Fin (m+1) → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles ε R S a →
        ∀ k : ℕ+, k₀ ≤ k → ∀ j : ℕ,
          let B := prepared D g j (T j)
          let U : SelectedPlaneWords := fun f n β col =>
            ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
              (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
                (fun x => x ∘ Sum.map π.symm id)
          let L := packet9LatticeProfiles a k
          Summable (fun s => ‖routeBTestedPlaneOccurrence D g j U a k s‖) ∧
            HasSum (fun e : Fin (m+1) → CoefficientRgEdge =>
              ((m+1).factorial : ℂ) * X.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 *
                ∏ i, L i (e i)) (∑' s, routeBTestedPlaneOccurrence D g j U a k s) := by
  obtain ⟨S₁,hS₁,hLine⟩ :=
    packet9RouteB_selectedFourierGuards_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂,hS₂,hPrice⟩ :=
    packet9RouteB_selectedFixedPriceSectors_of_proposition10 support hsupport hPrinted
  obtain ⟨S₃,hS₃,hLoc⟩ := hIncomingOnBand
  refine ⟨min S₁ (min S₂ S₃), lt_min hS₁ (lt_min hS₂ hS₃),?_⟩
  intro W b s P hSmall band hband hπ
  obtain ⟨δ₁,hδ₁,hLineP⟩ := hLine P (hSmall.trans (min_le_left ..)) band hband hπ
  obtain ⟨κ,ρ,Ci,Cg,Cp,x,δ₂,_,_,_,_,_,hδ₂,_,_,hPriceP⟩ :=
    hPrice P (hSmall.trans ((min_le_right ..).trans (min_le_left ..))) band hband hπ
  obtain ⟨κ',hκ',_,ρ',hρ',_,C,hC,δ₃,hδ₃,hLocP⟩ :=
    hLoc P (hSmall.trans ((min_le_right ..).trans (min_le_right ..))) band hband hπ 1 1 one_pos
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),?_⟩
  intro i g hg D A F hfin c hPinned X Z Q m hm
  have hG := (hLineP i g (hg.trans_le (min_le_left ..)) F hfin c hPinned).2
  have hMass := hPriceP i g (hg.trans_le ((min_le_right ..).trans (min_le_left ..))) F hfin c hPinned
  obtain ⟨T,Uord,hSeed,hData⟩ :=
    (hLocP i g (hg.trans_le ((min_le_right ..).trans (min_le_right ..)))).2 F hfin c hPinned (m+1)
  refine ⟨T, ⟨hSeed, κ', hκ', ρ', hρ', C, hC, Uord, ?_⟩, ?_⟩
  · intro j
    exact hData j
  intro ε R S
  obtain ⟨k₀,hDilation⟩ := packet9RouteB_exists_dilation_for_allocationBand hm hband
    (le_max_right R 0)
  refine ⟨k₀,?_⟩
  intro a ha k hk j B U L
  obtain ⟨_,hBand,hNoAlias⟩ := hDilation k hk
  have hkPos : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have hDiv := div_le_div_of_nonneg_right (le_max_left R 0) hkPos.le
  have hTot : ((m+1 : ℕ) : ℝ) * (R / ((k : ℕ) : ℝ)) < 2 * Real.pi :=
    (mul_le_mul_of_nonneg_left hDiv (by positivity)).trans_lt hNoAlias
  have hRatio l := (hData l).2.1
  obtain ⟨hIncoming,_,_,_,hOk,_,hPlane,WW,hWords,_⟩ := hData j
  have hFinite f n hf he hn β col := (hWords f n hf he hn β col).2.1
  have hNeutral f n hf he hn β col := (hWords f n hf he hn β col).2.2.2.2.2.2.2
  have hTest := (hPlane m rfl a k).2
  obtain ⟨hBBF,hBBFTest⟩ := (hMass j).2.2.2.2 m
  refine ⟨hTest,?_⟩
  simpa only [mul_one, routeBTestedPlaneOccurrence, L, X, D, A, packet7C3SelectedChart] using
    (packet9RouteBReference_hasSum_of_signedAllocation A band g c F hfin hPinned hRatio
      j m ha k (hDiv.trans hBand) hTot U (hG j) hFinite hNeutral
      (fun s => ⟨complexMeasure_isFiniteMeasure_variation _,
        hOk Fin.elim0 s.1 s.2 le_rfl ⟨.inr 0⟩⟩)
      hTest hBBF (hBBFTest a k) hIncoming)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

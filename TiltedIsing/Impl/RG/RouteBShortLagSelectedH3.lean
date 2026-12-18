-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input3Holds
public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOnTerminalCappedMatchedReferenceComponentsNear
public import TiltedIsing.Impl.RG.AtomicDensityShortLagSupply
public import TiltedIsing.Impl.RG.RouteBScaledPlaneIdentity
public import TiltedIsing.Impl.RG.RouteBSelectedTestedRowIdentification
public import TiltedIsing.Impl.RG.WardSelectedTerminalFromRemergeCaps
import TiltedIsing.Impl.RG.RouteBReferenceSelectedPairingReadout
import TiltedIsing.Impl.RG.RouteBReferenceScalarState

/-! # The Route B leaf readout with the selected physical scalar exit -/

public section

open MeasureTheory Set
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- Signed physical and restored reads at a common ordered colour pair
and connected logarithmic order. -/
@[expose] noncomputable def RouteBColourOrderAgreement (D : AdaptedInfraredCutoffData) (g ρ : ℝ)
    (Y R : ℕ → SelectedPlaneWords) : Prop :=
  ∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) → ∀ j (col : Colour),
    let G (x : Pos 0 2) := ∫ z : Pl, a 0 (col 0) (z + displacement D x) * a 1 (col 1) z
    let read W (o : SelectedP180ShapeHistory) := ∫ᵛ x, G x
      ∂[Bmul; selectedP180PlaneOccurrenceTerm D g j W col (.inr 1) o]
    ∀ n, (∑' o : {o // o.1.r + 1 = n}, read (Y j) o.val) =
      ∑' o : {o // o.1.r + 1 = n}, read (R j) o.val

/-- The memberwise result of the selected UV-first exit. The physical
words are chosen before the restored scalar receiver is supplied. -/
@[expose] noncomputable def RouteBSelectedPhysicalScalarExit (D : AdaptedInfraredCutoffData)
    (g ρ : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∃ Y : ℕ → SelectedPlaneWords, ∀ (U : State) (κ : ℝ), 0 ≤ κ →
    let R j := receiverWords D g c j (U j)
    absoluteRowsTaylorLocalized D g κ R →
    (∀ j col, IsFiniteMeasure (U j 0 2 Fin.elim0 col).variation ∧
      ∀ E, MeasurableSet E → HasSum (fun o : SelectedP180ShapeHistory =>
        selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o E)
        (U j 0 2 Fin.elim0 col E)) →
    RouteBColourOrderAgreement D g ρ Y R →
    ∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) →
      let J := coupled c a
      Packet9PlaneShellLimits D g J ∧
      ∀ j, let μ := U j 0 2 Fin.elim0
        (∀ col, IsFiniteMeasure (μ col).variation) ∧
        packet9PlaneShell D g J j = ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
          ∑ col : Colour, ∫ᵛ x,
            (∫ z : Pl, a 0 (col 0) (z + displacement D x) * a 1 (col 1) z) ∂[Bmul; μ col]

/-- The selected-exit form of H₃ at the supplied pinned orders. -/
@[expose] noncomputable def RouteBShortLagSelectedExitAt
    (A : AdaptedInfraredCutoffData) (g : ℝ) (cL : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' n, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^n •
      V f m hf χ α n).variation univ) ≠ ⊤) (T : State) : Prop :=
  let D := physicalNativeShellChart A
  let c (a : Fin 3) (χ : Bool) := cL a (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
  ∃ U : State, (∀ j f, 0 < f → U j f = T j f) ∧
    ∀ (bWide ρ r : ℝ), r ≤ ρ →
    let Z := packet9RouteBReferenceAllOrderTaylorRun A bWide g cL V hfin
    let Q := routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }
    let R j := receiverWords D g c j (U j)
    (hOccurrenceFourier : ∀ j a t (p : Pl), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : Pl := WithLp.toLp 2 ![k.1,k.2]
      HasSum (fun o : SelectedP180ShapeHistory => ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ x, packet8ForwardPhase q (displacement D x) ∂[Bmul; selectedP180PlaneOccurrenceTerm D g j (R j) ![a,t] (.inr 1) o])
        (p180Item5Plane 1 Q j a t k)) →
    (hExitOnMember : RouteBSelectedPhysicalScalarExit D g ρ c) →
    ∃ Y : ℕ → SelectedPlaneWords, RouteBColourOrderAgreement D g ρ Y R →
      ∀ ℓ : ℝ, 0 < ℓ →
      let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g cL V hfin)
      Packet8F54PlaneIdentity D g r (packet9ChiralityTransport D cL)
        (((ℓ : ℂ)^2)⁻¹) (X.routeBScale ℓ)

/-- Extend the supplied predecessor by its scalar sum. The positive-field
agreement retains the predecessor used for the incoming contraction. -/
theorem routeB_selectedExitAt_of_absoluteRows
    (A : AdaptedInfraredCutoffData) (g κ : ℝ) (cL : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' n, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^n •
      V f m hf χ α n).variation univ) ≠ ⊤) (T : State) (hκ : 0 ≤ κ)
    (hRows : let D := physicalNativeShellChart A
      let c (a : Fin 3) (χ : Bool) := cL a (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
      absoluteRowsTaylorLocalized D g κ (fun j => receiverWords D g c j (T j))) :
    RouteBShortLagSelectedExitAt A g cL V hfin T := by
  unfold RouteBShortLagSelectedExitAt
  intro D c
  obtain ⟨U, hPos, hWords, hSum⟩ := routeB_localizedScalarState_of_absoluteRows D g κ c T hκ hRows
  have hAbs : absoluteRowsTaylorLocalized D g κ (fun j => receiverWords D g c j (U j)) := by
    simp only [hWords]
    exact hRows
  refine ⟨U, hPos, ?_⟩
  intro bWide ρ r hr Z Q R hOccurrenceFourier hExitOnMember
  obtain ⟨Y, hExit⟩ := hExitOnMember
  refine ⟨Y, ?_⟩
  intro hOrders ℓ hℓ
  have hTestedPairing : RouteBSelectedTestedPairing D r 1 Q U :=
    routeB_selectedTestedPairing_of_occurrenceFourier D g κ r c U 1 Q hκ
      hAbs hSum hOccurrenceFourier
  have hScalarExit := hExit U κ hκ hAbs hSum hOrders
  have hPlane := packet9RouteB_restoredWardReceiver_of_scalarExit_and_testedPairing
    A bWide g ρ r cL V hfin 1 U hr hScalarExit hTestedPairing
  have hColour : packet9ChiralityTransport D cL = c := by
    funext a χ
    rw [packet9ChiralityTransport, packet9FlavorChiralityEquiv_symm]
  rw [hColour]
  exact packet8F54PlaneIdentity_routeBScale_of_planeIdentity hℓ hPlane

/-- On the canonical member, choose the physical words from the selected
exit and use the same scalar receiver for the Ward test and the exit. -/
theorem routeB_shortLagLeafH3_of_occurrenceFourier_and_selectedExit
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let I := (packet8_shortLagSelected_of_approvedInputs
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
      ε hε hsmall).choose
    let sel := I.hRun.selection
    ∃ S > (0 : ℝ), sel.s.val ≤ S → ∃ d > (0 : ℝ),
    ∀ (i : I.weights.weights × DressedSourceParameter sel.s.val sel.b),
      let A := movingNativeChart (sel.P.O i.1 i.2)
      let D := packet7C3SelectedChart sel.P i
      ∀ (g : ℝ), ‖g‖ < d → ∀ (cL : Fin 3 → Fin 2 → ℂ)
        (V : RouteBReferenceOrders)
        (hfin : ∀ f m hf χ α, (∑' n, (((g : ℂ) /
          (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^n •
          V f m hf χ α n).variation univ) ≠ ⊤), V.PinnedViaUV D →
      ∃ T, RouteBShortLagSelectedExitAt A g cL V hfin T := by
  intro ε hε hsmall I sel
  obtain ⟨S, hS, hReceiver⟩ :=
    routeB_selectedReceiverAbsoluteRows_of_proposition10 I.hRun.support.val I.hRun.support.property hPrinted
  refine ⟨S, hS, ?_⟩
  intro hs
  obtain ⟨κ, hκ, d, hd, hReceiver⟩ := hReceiver sel.P hs
  refine ⟨d, hd, ?_⟩
  intro i A D g hg cL V hfin hV
  obtain ⟨T, _, _, _, _, _, _, _, _, _, hRows, _⟩ := hReceiver i g hg V hfin cL hV
  exact ⟨T, routeB_selectedExitAt_of_absoluteRows A g κ cL V hfin T hκ.le hRows⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

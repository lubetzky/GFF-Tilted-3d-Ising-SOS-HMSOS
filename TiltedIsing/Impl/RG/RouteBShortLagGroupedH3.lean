-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagSelectedH3
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedTestedPairing
import TiltedIsing.Impl.RG.AtomicAnchoredFromVariation
import TiltedIsing.Impl.RG.SelectedTwoSourceHistorySum
import TiltedIsing.Impl.RG.RouteBReferenceScalarState
import TiltedIsing.Impl.RG.RouteBReferenceWardPairTransport

/-! # The selected scalar exit from signed degree and source-owner groups -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- The two signed log reads agree at fixed connected order, child degrees
and ordered source owners, with the field permutations inside each group. -/
@[expose] noncomputable def RouteBColourOrderRegrouping (D : AdaptedInfraredCutoffData)
    (g ρ : ℝ) (Y R : ℕ → SelectedPlaneWords) : Prop :=
  ∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) → ∀ j (col : Colour),
    let G (x : Pos 0 2) := ∫ z : Pl, a 0 (col 0) (z + displacement D x) * a 1 (col 1) z
    let read W (o : SelectedP180ShapeHistory) := ∫ᵛ x, G x
      ∂[Bmul; selectedP180PlaneOccurrenceTerm D g j W col (.inr 1) o]
    ∀ n,
      let O := {o : SelectedP180ShapeHistory // o.1.r + 1 = n}
      let key (o : O) : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin 2 → Fin (r+1)) :=
        ⟨o.val.1.r, o.val.1.fields, fun l => (o.val.1.sourceSlots l).1⟩
      ∀ k, (∑' o : {o : O // key o = k}, read (Y j) o.val.val) =
        ∑' o : {o : O // key o = k}, read (R j) o.val.val

/-- Sum the degree and owner groups inside each connected order. The
variation bounds justify both sums against the common profile test. -/
theorem routeB_colourOrderAgreement_of_regroup
    (D : AdaptedInfraredCutoffData) (g ρ : ℝ) (Y R : ℕ → SelectedPlaneWords)
    (hY : ∀ j col, (∑' o : SelectedP180ShapeHistory,
      (selectedP180PlaneOccurrenceTerm D g j (Y j) col (.inr 1) o).variation univ) ≠ ⊤)
    (hR : ∀ j col, (∑' o : SelectedP180ShapeHistory,
      (selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o).variation univ) ≠ ⊤)
    (hRegroup : RouteBColourOrderRegrouping D g ρ Y R) :
    RouteBColourOrderAgreement D g ρ Y R := by
  intro a ha j col G read n
  let O := {o : SelectedP180ShapeHistory // o.1.r + 1 = n}
  let key (o : O) : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin 2 → Fin (r+1)) :=
    ⟨o.val.1.r, o.val.1.fields, fun l => (o.val.1.sourceSlots l).1⟩
  obtain ⟨hG, C, _, hC⟩ := packet8_anchoredSchwartzTest_bounded_measurable (a 0 (col 0)) (a 1 (col 1))
  let : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
  have hSummable (W : SelectedPlaneWords)
      (hW : (∑' o : SelectedP180ShapeHistory,
        (selectedP180PlaneOccurrenceTerm D g j W col (.inr 1) o).variation univ) ≠ ⊤) :
      Summable (read W) := by
    let μ o := selectedP180PlaneOccurrenceTerm D g j W col (.inr 1) o
    obtain ⟨_, _, _, _, _, _, _, hRead, _⟩ :=
      packet8_signedHistorySums_of_eventualMajorant (fun _ => μ) μ (fun o => (μ o).variation univ)
        hW (fun _ => le_rfl) (.of_forall fun _ _ => le_rfl)
        (fun _ => by simpa only [VectorMeasure.etvDist_self] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) atTop (𝓝 0)))
    exact (hRead G (hG.comp (measurable_displacement D)) C (fun x => hC (displacement D x))).summable
  have hLeft : Summable (fun o : O => read (Y j) o.val) :=
    (hSummable _ (hY j col)).comp_injective Subtype.val_injective
  have hRight : Summable (fun o : O => read (R j) o.val) :=
    (hSummable _ (hR j col)).comp_injective Subtype.val_injective
  exact (hLeft.hasSum.tsum_fiberwise key).tsum_eq.symm.trans
    ((tsum_congr (hRegroup a ha j col n)).trans (hRight.hasSum.tsum_fiberwise key).tsum_eq)

/-- The grouped exit uses the tested pairing and the physical word family
on one scalar extension of the selected predecessor. -/
@[expose] noncomputable def RouteBShortLagGroupedExitAt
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
    (hTestedPairing : RouteBSelectedTestedPairing D r 1 Q U) →
    (hExitOnMember : RouteBSelectedPhysicalScalarExit D g ρ c) →
    ∃ Y : ℕ → SelectedPlaneWords,
      (hPhysicalMass : ∀ j col, (∑' o : SelectedP180ShapeHistory,
        (selectedP180PlaneOccurrenceTerm D g j (Y j) col (.inr 1) o).variation univ) ≠ ⊤) →
      (hRegroup : RouteBColourOrderRegrouping D g ρ Y R) →
      ∀ ℓ : ℝ, 0 < ℓ →
      let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g cL V hfin)
      Packet8F54PlaneIdentity D g r (packet9ChiralityTransport D cL)
        (((ℓ : ℂ)^2)⁻¹) (X.routeBScale ℓ)

/-- The scalar extension retains the positive-field predecessor and uses
the same state in the Ward pairing and the physical exit. -/
theorem routeB_groupedExitAt_of_absoluteRows
    (A : AdaptedInfraredCutoffData) (g κ : ℝ) (cL : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' n, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^n •
      V f m hf χ α n).variation univ) ≠ ⊤) (T : State) (hκ : 0 ≤ κ)
    (hRows : let D := physicalNativeShellChart A
      let c (a : Fin 3) (χ : Bool) := cL a (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
      absoluteRowsTaylorLocalized D g κ (fun j => receiverWords D g c j (T j))) :
    RouteBShortLagGroupedExitAt A g cL V hfin T := by
  unfold RouteBShortLagGroupedExitAt
  intro D c
  obtain ⟨U, hPos, hWords, hSum⟩ := routeB_localizedScalarState_of_absoluteRows D g κ c T hκ hRows
  have hAbs : absoluteRowsTaylorLocalized D g κ (fun j => receiverWords D g c j (U j)) := by
    simpa only [hWords] using hRows
  refine ⟨U, hPos, ?_⟩
  intro bWide ρ r hr Z Q R hTestedPairing hExitOnMember
  obtain ⟨Y, hExit⟩ := hExitOnMember
  refine ⟨Y, ?_⟩
  intro hPhysicalMass hRegroup ℓ hℓ
  have hOrders := routeB_colourOrderAgreement_of_regroup D g ρ Y R hPhysicalMass
    (routeB_localizedScalarVariation_of_absoluteRows D g κ R hκ hAbs) hRegroup
  have hScalarExit := hExit U κ hκ hAbs hSum hOrders
  have hPlane := packet9RouteB_restoredWardReceiver_of_scalarExit_and_testedPairing
    A bWide g ρ r cL V hfin 1 U hr hScalarExit hTestedPairing
  have hColour : packet9ChiralityTransport D cL = c := by
    funext a χ
    rw [packet9ChiralityTransport, packet9FlavorChiralityEquiv_symm]
  rw [hColour]
  exact packet8F54PlaneIdentity_routeBScale_of_planeIdentity hℓ hPlane

/-- Instantiate the grouped exit at the canonical ShortLag member. -/
theorem routeB_shortLagLeafH3_of_testedPairing_and_regroupedExit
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
      ∃ (T Uord : State) (k ρ C : ℝ), 0 < k ∧ 1 ≤ ρ ∧ 0 < C ∧
        T 0 = packet9RouteBReferencePlaneSeed D g cL V hfin ∧
        (∀ j, RouteBReceiverLocalizedAt D g k ρ C 2 T Uord j) ∧
        RouteBShortLagGroupedExitAt A g cL V hfin T := by
  intro ε hε hsmall I sel
  obtain ⟨S, hS, hReceiver⟩ :=
    routeB_selectedReceiverAbsoluteRows_of_proposition10 I.hRun.support.val I.hRun.support.property hPrinted
  refine ⟨S, hS, ?_⟩
  intro hs
  obtain ⟨κ, hκ, d, hd, hReceiver⟩ := hReceiver sel.P hs
  refine ⟨d, hd, ?_⟩
  intro i A D g hg cL V hfin hV
  obtain ⟨T, Uord, k, ρ, C, hk, hρ, hC, _, hSeed, hRows, hLocalized⟩ :=
    hReceiver i g hg V hfin cL hV
  exact ⟨T, Uord, k, ρ, C, hk, hρ, hC, hSeed, hLocalized,
    routeB_groupedExitAt_of_absoluteRows A g κ cL V hfin T hκ.le hRows⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

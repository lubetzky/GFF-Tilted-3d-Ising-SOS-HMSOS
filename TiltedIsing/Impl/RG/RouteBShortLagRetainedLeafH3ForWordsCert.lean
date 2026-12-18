-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagCompactReceiverWords

/-! # H₃ at the retained caps for supplied physical words -/

public section

open MeasureTheory Set TiltedIsing.Impl.Height
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- The body of the certified physical scalar exit at the supplied words and test radius.
The positive-field seed and receiver localization also hold after filling the scalar rows. -/
@[expose] noncomputable def RouteBSelectedPhysicalScalarExitAtWordsCert
    (D : AdaptedInfraredCutoffData) (g r : ℝ) (cL : Fin 3 → Fin 2 → ℂ)
    (Y : ℕ → SelectedPlaneWords) : Prop :=
  let c := packet9ChiralityTransport D cL
  (∀ j col, (∑' o : SelectedP180ShapeHistory,
    (selectedP180PlaneOccurrenceTerm D g j (Y j) col (.inr 1) o).variation univ) ≠ ⊤) ∧
  ∀ (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' n, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^n • V f m hf χ α n).variation univ) ≠ ⊤),
    V.PinnedViaUV D →
    ∀ (T Uord : State) (k w C : ℝ),
      (∀ f, 0 < f → T 0 f = packet9RouteBReferencePlaneSeed D g cL V hfin f) →
      (∀ j, RouteBReceiverLocalizedAt D g k w C 2 T Uord j) →
      ∀ κV : ℝ, 0 ≤ κV →
      let R j := receiverWords D g c j (T j)
      absoluteRowsTaylorLocalized D g κV R →
      (∀ j col, IsFiniteMeasure (T j 0 2 Fin.elim0 col).variation ∧
        ∀ E, MeasurableSet E → HasSum (fun o : SelectedP180ShapeHistory =>
          selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o E)
          (T j 0 2 Fin.elim0 col E)) →
      RouteBColourOrderAgreement D g r Y R →
      ∀ a : Profiles 2, (∀ h, Packet9SourceBandTest r (a h)) →
        let J := coupled c a
        Packet9PlaneShellLimits D g J ∧
        ∀ j, let μ := T j 0 2 Fin.elim0
          (∀ col, IsFiniteMeasure (μ col).variation) ∧
          packet9PlaneShell D g J j = ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
            ∑ col : Colour, ∫ᵛ x,
              (∫ z : Pl, a 0 (col 0) (z + displacement D x) * a 1 (col 1) z) ∂[Bmul; μ col]

/-- The retained receiver certificate serves every supplied word family
with the physical exit and the exchanged equality on the test ball. -/
@[expose] noncomputable def RouteBTransportedLeafH3AtForWordsCert
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (band ρ : ℝ) : Prop :=
  ∃ d > (0 : ℝ),
  ∀ (i : W.weights × DressedSourceParameter s.val b),
    let A := movingNativeChart (P.O i.1 i.2)
    let D := packet7C3SelectedChart P i
    ∀ (g : ℝ), ‖g‖ < d → ∀ (cL : Fin 3 → Fin 2 → ℂ)
      (V : RouteBReferenceOrders)
      (hfin : ∀ f m hf χ α, (∑' n, (((g : ℂ) /
        (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^n •
        V f m hf χ α n).variation univ) ≠ ⊤), V.PinnedViaUV D →
    ∃ (T Uord : State) (k w C : ℝ),
      T 0 = packet9RouteBReferencePlaneSeed D g cL V hfin ∧
      (∀ j, RouteBReceiverLocalizedAt D g k w C 2 T Uord j) ∧
      ∀ r, r ≤ ρ → r ≤ band →
        ∀ Y : ℕ → SelectedPlaneWords,
          RouteBSelectedPhysicalScalarExitAtWordsCert D g r cL Y →
          let B j := routeBReceiverAlternated (prepared D g j (T j))
          (hRegroupY : ∀ j i t (p : ReferenceSamplingPlane), p ∈ Metric.ball 0 r →
            let k := packet8Refl p
            let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
            ∀ n (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)),
              routeB_scalarDegreeOwnerExchangedSum D g j (Y j) ![i,t] q d owner =
                routeB_scalarDegreeOwnerExchangedSum D g j (B j) ![i,t] q d owner) →
          ∀ ℓ : ℝ, 0 < ℓ →
            let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A band g cL V hfin)
            Packet8F54PlaneIdentity D g r (packet9ChiralityTransport D cL)
              (((ℓ : ℂ)^2)⁻¹) (X.routeBScale ℓ)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

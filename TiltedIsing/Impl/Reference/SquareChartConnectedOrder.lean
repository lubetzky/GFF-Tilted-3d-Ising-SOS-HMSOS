-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeConnectedOrder
public import TiltedIsing.Impl.Reference.SquareChartConnectedReadout
public import TiltedIsing.Impl.Reference.SquareChartUnaryFamily
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import Mathlib.Tactic

/-! # Native square-chart connected orders on the certified plateau -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- At the named plateau cap, the signed lattice subset rows sum on the
receiving mask to the native field-divided cumulant for each ordered tuple.
The rooted normalization is `1/r!` with `r+1` vertices. -/
theorem selectedNativeSquareConnectedOrder_of_plateauCap :
    ∃ δ > (0 : ℝ),
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
      (P : VacuumPacketOneMember W support s b),
    ∃ θ Γ κ₀ ρ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < ρ₀ ∧
      ∀ (ρ : ℝ), ρ₀ ≤ ρ →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let e := nativeUVC3PositionEquiv (packet7C3Parameters D) (c/2) (packet7C3PositionScale_pos D)
      let site := e ∘ rgIntegerDisplacement
      ‖nativeStepRatio D g j‖ ≤ 1/2 → Packet7R1PlateauCapAt D j δ →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ (ζ : ℂ), ‖ζ‖ ≤ 17/16 →
      ∀ {r m : ℕ}, 0 < r →
      ∀ (f src : Fin (r+1) → ℕ), (∀ l, Even (f l)) →
      ∀ (β : ∀ l, Fin (f l) → Bool × Bool)
        (dirs : ∀ l, Fin (f l) → List (Fin 2)), (∀ l u, (dirs l u).length ≤ 2) →
      ∀ (keep : Fin m ≃ Σ l, Fin (src l)),
      let Inputs := ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ
      let K := ∀ l, Finset (Fin (f l))
      let M l (U : VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ) :=
        nativeJetMass (T L) κ ρ R R (dirs l) U
      ∃ (n : K → ℕ) (γ : ∀ k, Fin (n k) → Bool × Bool)
        (d : ∀ k, Fin (n k) → List (Fin 2))
        (C : ∀ k, Inputs → VectorMeasure ((Fin (n k) ⊕ Fin m) → ℝ × ℝ) ℂ),
        (∀ k, n k = ∑ l, (k l).card) ∧ (∀ k u, (d k u).length ≤ 2) ∧
        (∀ (U : Inputs) [∀ l, IsFiniteMeasure (U l).variation],
          (∀ k, IsFiniteMeasure (C k U).variation) ∧
          (∀ k, ¬ (0 < n k ∧ Even (n k)) → C k U = 0) ∧
          (∀ u : Finset (Fin (4*irDim c L)),
            let Q := nativeReceivingLowModeProjection c L (j+1)
            let read := (basis _).coord u
            let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
            let input l := nativeSuccessorPairedJetWord c L (T L) a (β l) (dirs l) (U l)
            read 1 = 0 →
            (∀ Y, read (Q Y) = read Y) →
            (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L (T L) z l) = 1) →
            (∑ k, read (Q (nativeSuccessorPairedJetWord c L (T L) a (γ k) (d k) (C k U)))) =
              (r.factorial : ℂ)⁻¹ * read (Q (rescaleEven ζ
                (phiEmbed (gaussianCovarianceJointCumulant
                  (Matrix.diagonal (nativeReceivingCovariance D g L j))
                  (fun l => splitAlg (substitute (input l)))))))) ∧
          (∀ k E, MeasurableSet E →
            Disjoint E (range (fun z : (Fin (n k) ⊕ Fin m) → ℤ × ℤ => site ∘ z)) →
            C k U E = 0) ∧
          (∑ k, nativeJetMass (T L) κ ρ (R/2) R (d k) (C k U)) ≤
            4 * (4/3 : ℝ≥0∞)^m * (ENNReal.ofReal θ ^ r * ∏ l, M l (U l))) ∧
        ∀ (U V : Inputs) [∀ l, IsFiniteMeasure (U l).variation]
          [∀ l, IsFiniteMeasure (V l).variation],
          (∑ k, nativeJetMass (T L) κ ρ (R/2) R (d k) (C k U - C k V)) ≤
            4 * (4/3 : ℝ≥0∞)^m * (ENNReal.ofReal θ ^ r *
              ∑ l, ∏ a, M a (if a = l then U a - V a else if a < l then U a else V a)) := by
  obtain ⟨δ, hδ, H⟩ := selectedNativeLatticeConnectedOrder_of_small_plateau
  refine ⟨δ, hδ, ?_⟩
  intro W support b s P
  obtain ⟨θ, Γ, κ₀, ρ₀, hθ, hΓ, hκ₀, hρ₀, H⟩ := H P
  refine ⟨θ, Γ, κ₀, ρ₀, hθ, hΓ, hκ₀, hρ₀, ?_⟩
  intro ρ hρ i g j D c T R e site hz hplateau L hL _ _ κ hκ hκ₀ ζ hζ
    r m hr f src hf β dirs hdirs keep Inputs K M
  obtain ⟨n, γ, d, C₀, C, hn, hd, hC, hDiff⟩ :=
    H ρ hρ i g j hz hplateau hL κ hκ hκ₀ ζ hζ hr f src hf β dirs hdirs keep
  refine ⟨n, γ, d, C, hn, hd, ?_, hDiff⟩
  intro U _
  obtain ⟨hFin, hZeroRows, hPair, hRead, hSupp, hMass⟩ := hC U
  refine ⟨fun k => (hFin k).2, hZeroRows, ?_, hSupp, hMass⟩
  intro u Q read a input hZero hMask hNeutral
  let _ (k : K) := (hFin k).1
  let test (q : ℕ) (α : Fin q → Bool × Bool) (ds : Fin q → List (Fin 2))
      (y : (Fin q ⊕ Fin m) → ℝ × ℝ) : ℂ :=
    nativeOrdinaryLabelledRetainedRead c L (T L) a read α
      (fun l => (ds l).map ![(1,0),(0,1)]) (y ∘ Sum.inl)
  have ht (q : ℕ) (α : Fin q → Bool × Bool) (ds : Fin q → List (Fin 2)) :=
    nativeOrdinaryLabelledRetainedRead_measurable_bounded c L (T L) a read α
      (fun l => (ds l).map ![(1,0),(0,1)])
  refine nativeSquareConnectedTuple_maskedCoord_of_subsetRows D g j hL hf β dirs keep U
    n γ d (fun k => C₀ k U) (fun k => C k U) ζ u hZero hMask ?_ (fun k => hRead k a) ?_
  · intro q α ds y z
    exact nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral
      c L (T L) a u hNeutral q α (fun l => (ds l).map ![(1,0),(0,1)]) y z
  · exact hPair test
      (fun q α ds => (ht q α ds).1.comp (Measurable.of_eval fun _ => measurable_pi_apply _))
      (fun q α ds => let ⟨B, hB⟩ := (ht q α ds).2; ⟨B, fun y => hB (y ∘ Sum.inl)⟩)

end TiltedIsing.Impl.Reference.Packet7R1

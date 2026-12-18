-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSingletonSplitOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitCutoffIndex
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartScale
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitSum
import Mathlib.Tactic

/-! # Sum the original vacuum order differences for any labelled word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The original bare absolute mass dominates both the regular and omitted
fibres. Periodization then identifies the signed split sum on the same word. -/
theorem physicalVacuumTreeSplitCutoff_allWord_hasSum_of_jointMass
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (himage : ∀ j : Fin 2, ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    {E : Finset CoefficientRgEdge} {m : ℕ} (edges : Fin (m+1) → E) (v : JetFlowLocalVector)
    (U : SourceWord → Raw) (g : JetKernelOneStepPairingData (physicalKernelChart (movingNativeChart O) false).p) :
    let word := edges
    let Z := physicalTorusCompensatedUVPolynomial D β ξ hT G S O cut r G.sites E
    let aug := Grassmann.grassmannScalarPart G.modes
    let ratio A := aug (physicalTorusFirstShellMoment G (movingNativeChart O) v (Z A)) / aug (Z A)
    let read k := coefficientRgSourceTaylorReadout (fun X =>
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 1 (k+1) -
        physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 0 (k+1)) word
    let bare (j : Fin 2) := physicalVacuumPositivePlanarCutoffOrder D β ξ hT cut S O word j
    let coeff (γ : Fin m → rgPeriodLattice T.basis) :=
      connectedScalar g U (List.ofFn (vacuumLiftedSourceEdge T (Subtype.val ∘ word) γ))
    let torus := coefficientRgSourceTaylorReadout (fun A => Complex.log (ratio A / ratio 0)) word
    let row (z : Σ k, PhysicalVacuumTreeSplitCutoffIndex D hT word k) :=
      physicalVacuumTreeSplitCutoffRow D β ξ hT G cut S O r word z.2
    (∀ j : Fin 2, Summable (fun i : Σ k, VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ word) k =>
      ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ word)
        i.2.1 i.2.2.1 i.2.2.2 j‖)) →
    HasSum read torus →
    HasSum (fun k => bare 1 k - bare 0 k) (∑' γ, coeff γ) →
    Summable (fun z => ‖row z‖) →
    HasSum row (torus - ∑' γ, coeff γ) := by
  intro word Z aug ratio read bare coeff torus row hBare hTorus hPlanar hMass
  have horder (k : ℕ) : HasSum (fun z => row ⟨k,z⟩) (read k - (bare 1 k - bare 0 k)) := by
    have hR := physicalVacuumPositivePlanarCutoff_regularMass_of_summable hT cut word hBare
    have hO (j : Fin 2) :=
      physicalVacuumPositivePlanarCutoff_omittedMass_of_summable hT cut word hBare j k
    have h := physicalVacuumTreeSplit_hasSum_order_word_of_periodization_and_bareMass
      D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂ S O r himage word k hO
      (fun j => (hR.prod_factor j).sigma_factor k)
    exact (physicalVacuumTreeSplitCutoff_hasSum_order_of_splitMass
      D β ξ hT G cut S O r word _ h.1 h.2).2
  apply hMass.of_norm.hasSum_iff.mpr
  rw [hMass.of_norm.tsum_sigma, ← (hTorus.sub hPlanar).tsum_eq]
  exact tsum_congr fun k => (horder k).tsum_eq

end TiltedIsing.Impl.RG.Packet3


-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhysicalBlocks
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceMember
import Mathlib.Tactic

/-! # One-source contractions on the selected moving first-step member -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The input and free state at zero have their exact weighted
coordinates in the same centered chart. Only the bare field is
quadratic. The input defect includes the marked UV terms
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
structure HmsosSampledOneSourceInitialAt
    (D : AdaptedInfraredCutoffData) (κ ρ C d : ℝ) (U₀ : SourceRGRawKernel) where
  bare : SourceRGRawKernel
  bareState : SourceRGRawSourceSpace
  state : SourceRGRawSourceSpace
  bare_coord : ∀ i, bareState i =
    (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell 0) i : ℂ) *
      bare (2 * i.1 + 2) i.2.1 i.2.2
  bare_quadratic : ∀ n, n ≠ 2 → ∀ α x, bare n α x = 0
  bare_bound : ‖bareState‖ ≤ C
  state_coord : ∀ i, state i =
    (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell 0) i : ℂ) *
      U₀ (2 * i.1 + 2) i.2.1 i.2.2
  defect : ‖state - bareState‖ ≤ C * d

set_option backward.isDefEq.respectTransparency false in
/-- The moving first-step member supplies the contraction packet at the
same independent source weight as its ordinary and marked bounds. The
initial differentiability and every running value envelope, derivative
and spatial row are obtained on this member before forming the
normalized remainder trajectory (§5.5.1 [`sec:bulk-sources`]). -/
theorem hmsosSampledOneSourceContractionsAt_of_markedNorm_seed_and_ordinaryBounds
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M C η : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hflow : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hbalanced : ∀ S, ¬ InitialEndpointBalancedSupport S → ∀ m, w S m = 0)
    (a b c : {x : ℝ // 0 < x}) (R : NNReal) (hR : 0 < R)
    (hmarked : firstBulkSourceMarkedNorm w a c R < ⊤)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hη : 0 < η) (hmargin : b.val + η ≤ a.val)
    (hscale : (D.shell.dStar : ℝ) ≤ 1)
    (hspace : κ * Real.sqrt (infraredScale D.shell 0) ≤ b.val)
    (hinitial : 2 * ρ * Real.sqrt (infraredScale D.shell 0) < c.val)
    (hdegree : 20 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) < 1 / 2)
    (H : ∀ j, SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j))
    (hcut : ∀ j, ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi)
    (hV : ∀ j, (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory
      O.initialInteraction j).normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal (M * O.dBeta))
    (hops : ∀ j, Nonempty (HmsosSampledOneSourceShellOperators D O κ ρ C j))
    (e : CoefficientRgEdge) :
    let δ₀ := coefficientRgFirstStepSourceField (F := {e}) w D.shell.p
    let direction : CoefficientRgFiniteSource {e} := fun _ => 1
    let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
    let U₀ : SourceRGRawKernel := fun n α x => sourceRGRawOneSource
      (sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory O.initialInteraction δ₀ 0)
      direction n α (fun l => x l + u)
    Nonempty (HmsosSampledOneSourceInitialAt D κ ρ C O.dBeta U₀) →
    Nonempty (HmsosSampledOneSourceContractionsAt D O δ₀ direction κ ρ C) := by
  classical
  intro δ₀ direction u U₀ hseed
  obtain ⟨init⟩ := hseed
  let G (j : ℕ) := Classical.choice (H j).1.2
  have hs (j : ℕ) : infraredScale D.shell j ≤ 1 := (infraredScale_le_dStar D.shell j).trans hscale
  obtain ⟨hdiff, hder, hrows, hU⟩ :=
    hmsosSampledOneSourceDifferentiableRowsAndDiscMass_of_markedNorm_and_shellBounds
      O hflow hnorm hnormSmall w a b c R hR hmarked hκ.le hρ hM hη hmargin
      (hs 0) hspace hinitial hdegree hsmall G hV e
  have hUext (j : ℕ) : SourceRGRawExteriorField (sourceRGRawOneSource
      (sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory O.initialInteraction δ₀ j)
      direction) := by
    apply sourceRGRawOneSource_exteriorField_of_values
    apply sourceRGSourceFieldDifference_exteriorField_of_initial
    exact fun A => coefficientRgFirstStepSourceField_exteriorField_of_balancedSupports w D.shell.p A hbalanced
  have hU₀ : SourceRGRawExteriorField U₀ := by
    refine ⟨fun n α x π => (hUext 0).1 n α (fun l => x l + u) π, ?_⟩
    exact fun n α x hc => (hUext 0).2 n α (fun l => x l + u) hc
  obtain ⟨R₀, heq⟩ := hmsosSampledOneSourceChartAt_of_exactCoordinates D 0 hκ.le hρ U₀
    init.state hU₀ init.state_coord
  have hi : ‖R₀.state - init.bareState‖ ≤ C * O.dBeta := by rw [heq]; exact init.defect
  have hRatio : Real.sqrt cΓ / ρ ≤ 1 / 20 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hreserve (j : ℕ) : Real.sqrt (‖(O.prescribedHistory.normalization j)⁻¹‖ / 2) +
      Real.sqrt cΓ / ρ ≤ 4 / 5 := by
    have h := O.sourceNormalization_inv_norm_le_of_causal hflow hnorm
      (hnormSmall.trans (by norm_num : (1 / 32 : ℝ) ≤ 1 / 2)) j
    have hn : Real.sqrt (‖(O.prescribedHistory.normalization j)⁻¹‖ / 2) ≤ 3 / 4 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      linarith
    linarith
  have hVfin (j : ℕ) :
      let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
      V.FiniteAt κ ρ (infraredScale D.shell j) ∧
        (V.normAt κ ρ (infraredScale D.shell j)).toReal ≤ M * O.dBeta := by
    intro V
    have hd : 0 ≤ O.dBeta := by rw [O.dBeta_eq]; positivity [O.movingConstant_pos]
    refine ⟨(hV j).trans_lt ENNReal.ofReal_lt_top, ?_⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hV j)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hM hd))
  have hdeg : 16 * Real.sqrt cΓ ≤ ρ := by linarith [Real.sqrt_nonneg cΓ]
  obtain ⟨A⟩ := hmsosSampledOneSourceProjectedBlocks_of_shellOperators D O δ₀ direction u hflow hnorm
    hnormSmall hκ hρ hdeg hsmall.le hM hops hdiff hder hUext (fun j k => hrows j (2 * k + 2))
    hU H hs hcut hreserve hVfin
  exact hmsosSampledOneSourceContractions_of_projectedBlocks D O δ₀ direction u hflow hnorm
    hnormSmall hκ.le hρ.le A hdiff hder (fun j k => hrows j (2 * k + 2)) init.bare init.bareState
    init.bare_coord init.bare_quadratic init.bare_bound R₀ hi

end TiltedIsing.Impl.RG

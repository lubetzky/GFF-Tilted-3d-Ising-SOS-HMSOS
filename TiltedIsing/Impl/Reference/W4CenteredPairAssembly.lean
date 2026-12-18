-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4DepthZeroRemaining

/-! # Depth-one pair mass from the signed ordinary and centred marked rows -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}

private theorem pairMass_tendsto
    {I : ℕ → Fin 2 → Type*} (f : ∀ j m, I j m → ℕ)
    (dirs : ∀ j m i, Fin (f j m i) → List (Fin 2))
    (T : ℝ → ℝ) (κ ρ : ℝ) (r : ℕ → ℝ) (j : ℕ)
    (D : ∀ L, NativeJetPositionPair f dirs T κ ρ r j L)
    (h : ∀ m, Tendsto (fun L => nativeJetFamilyMassAt (f j m) (T L) κ ρ (r j) (r j)
      (dirs j m) (D L m).val) atTop (𝓝 0)) :
    Tendsto (fun L => nativeJetPositionPairMass f dirs T κ ρ r j L (D L)) atTop (𝓝 0) := by
  have hReal (m : Fin 2) :
      Tendsto (fun L => nativeJetFamilyRealNorm m.val (f j m) (T L) κ ρ (r j) (r j)
        (dirs j m) (D L m)) atTop (𝓝 0) := by
    have hm := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (h m)
    rw [ENNReal.toReal_zero] at hm
    exact hm
  simpa only [nativeJetPositionPairMass, Fin.sum_univ_two, add_zero] using
    (hReal 0).add (hReal 1)

/-- The two weighted measure limits supply the pair-mass clause. The word
identities are used only to transport these limits to the consumer's rows. -/
theorem packet7W4_centeredPairMassLimit_of_sectorLimits (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε κ ρ : ℝ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ)
    (hκ : 0 ≤ κ)
    (hLimits : ∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}, Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
    let G := packet7C3SelectedChart P i
    let base := Packet7W1SelectedCombinedBase G 1
    let b₀ := packet7C3ComplexOutgoingDensity G g.1 0 1
    let planeContacts (k : ℕ) : ∀ m, NativePositionLocalLabel m → ℂ := Fin.cases
      (nativePositionPrescribedContacts G g.1 1 (k+1) 0)
      (fun _ β => b₀⁻¹ * nativePositionPrescribedMarkedContacts G g.1 1 (k+1) β)
    let x (L : ℝ) := nativeCalibratedInsertion G g.1 1 L 0
    let incomingT (L : ℝ) := nativePositionTorusTrack base G g.1 0
      (packet7W1SelectedCombinedTorusSeed G g.1 1 (seedT g)) 0 L
    let centeredT (L : ℝ) := if hT : 0 < packet7InitialRadius G / 2 * L then
      haveI : Fact (0 < packet7InitialRadius G / 2 * L) := ⟨hT⟩
      haveI : Fact (0 < ((2 : ℝ)^0)⁻¹ * (packet7InitialRadius G / 2 * L)) := ⟨by positivity⟩
      nativePositionColumnRowsT (nativePositionTrackLabels base 0).2
        G g.1 1 0 L (incomingT L) (x L)
      else 0
    let outgoingT (L : ℝ) := nativePositionTorusTrack base G g.1 0
      (packet7W1SelectedCombinedTorusSeed G g.1 1 (seedT g)) (Nat.succ 0) L
    let incomingP := packet7W1SelectedCombinedPlaneSeed G g.1 1 (seedP g)
    let centeredP := nativePositionShellRowsP (nativePositionTrackLabels base 0).2
      nativePositionLocalWordLabels G g.1 0 incomingP
        (Fin.cases (nativePositionPrescribedContacts G g.1 1 (0+1) 0) (fun _ _ => 0))
    let outgoingP : NativePositionWords (nativePositionTrackLabels base 1).2 :=
      nativePositionShellRowsP base.2 nativePositionLocalWordLabels G g.1 0 incomingP (planeContacts 0)
    let labels := (nativePositionTrackLabels base 1).2
    let T (L : ℝ) := packet7InitialRadius G / 2 * L
    let r : ℝ := ((2 : ℝ) ^ (1 : ℕ))⁻¹
    Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0) (T L) κ ρ r r
      (labels.directions 0) (outgoingT L 0 - outgoingP 0)) atTop (𝓝 0) ∧
    Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 1) (T L) κ ρ r r
      (labels.directions 1) (b₀ • centeredT L 1 - b₀ • centeredP 1)) atTop (𝓝 0)) :
    Packet7W4CenteredPairMassLimit P i R ε κ ρ hκ seedT seedP U V := by
  intro hWords g hPrefix
  have ⟨hU₀, hU₁, hV₀, hV₁⟩ := hWords g hPrefix
  have ⟨h₀, h₁⟩ := hLimits g hPrefix
  apply pairMass_tendsto
  intro m
  fin_cases m
  · refine h₀.congr ?_
    intro L
    congr 1
    funext l
    exact congrArg₂ (· - ·) (hU₀ L l).symm (hV₀ l).symm
  · refine h₁.congr ?_
    intro L
    congr 1
    funext l
    exact congrArg₂ (· - ·) (hU₁ L l).symm (hV₁ l).symm

end TiltedIsing.Impl.Reference.Packet7R1

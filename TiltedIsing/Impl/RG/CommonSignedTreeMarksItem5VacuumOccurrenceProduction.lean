-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRegularLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionEnvelopeAssembly

/-! # Production vacuum convergence from the finite occurrence norm -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The production vacuum limit consumes the occurrence envelope from the
positive-shell induction directly. The same cap bounds the predecessor
coefficients on the complete lattice, uniformly over absolute anchors. -/
theorem tendsto_scalar_and_hasSum_of_occurrenceEnvelopes
    {D : KernelChart} (B : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff, (B.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ K)
    (hordinary : ∀ k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a y)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k a y)))
    (hsource : ∀ f k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a y)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a y)))
    {κ b c₁ cΓ R τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hτ : 0 ≤ τ)
    (hShell : D.loc = .sine → j ≠ 0 →
      SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R)
    (hO : wickJoinedNormAt (B.ordinaryRemainder j) κ b (infraredScale D.shell j) < ⊤)
    (C : ℕ → ENNReal) (hC : ∀ m < (e.1 :: e.2).length, C m < ⊤)
    (hE : ∀ m < (e.1 :: e.2).length, ∀ F : Item5Cutoff,
      Env (item5RelativeOccurrenceRow (B.addressRemainder j)
        (D.item5PositiveAddressTransport.remainder B j m) F
        (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b
        (infraredScale D.shell j) (infraredScale D.shell j)) (C m)) :
    Tendsto (fun F : Item5Cutoff => B.centeredScalar F.1 j e) Item5Cutoff.exhaustion
        (𝓝 (connectedScalar (B.paired j) (B.sourcePrepared j) (e.1 :: e.2))) ∧
      HasSum (fun d : Item5VacuumColor => d.productionCoefficient (B.paired j) (B.sourcePrepared j) e)
        (connectedScalar (B.paired j) (B.sourcePrepared j) (e.1 :: e.2)) := by
  let s := infraredScale D.shell j
  apply B.tendsto_scalar_and_hasSum_of_remainderEnvelopes hValid j e hK hmass hordinary hsource
    hκ hb hShell hO C hC
  intro m hm
  exact B.sourcePrefix_env_of_movingRemainder j m κ b s s hsource
    (B.relativeRemainder_env_exhaustion_of_occurrences j m hValid
      (D.item5PositiveAddressTransport.remainder B j) κ b s s hτ (hE m hm))

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

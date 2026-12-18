-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceTwoSourcePreparedEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CommonPredecessors
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionEnvelopeAssembly

/-! # Two-source prepared mass from the Item 5 common predecessors -/

public section

open Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The untagged common-predecessor estimate pays the two-source prepared
sector of a single expansion on the whole relative lattice. The same
cutoff exhaustion identifies the resulting prefix. -/
theorem twoSourcePrepared_env_of_commonPredecessor
    {D : KernelChart} (P : Item5PrescribedExpansion D)
    {κ κ₀ τ b ε B₀ ρ Cend Cz Cs c₁ cΓ M δ E ET S ST : ℝ} {J j : ℕ}
    (hValid : ∀ k, D.sampler.Valid D.shell (k+1))
    (hτ : 0 ≤ τ) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
    (hP : P.Admissible κ₀ (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 J)
    (hDiff : P.DifferenceBudget P κ₀ (2*b) ρ c₁ cΓ M 0 0 (fun _ => 0) J)
    (pred : Item5CommonPredecessorBounds D κ₀ ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 1 E ET S ST)
    (hj : j ≤ J) (hInv : ‖(1 + (P.toPrimitive.history j).2)⁻¹‖ ≤ 2)
    (hsource : ∀ f n a x, Tendsto (fun F : Item5Cutoff =>
      (P.toPrimitive.centeredPrefix F.1 j).source f n a x) Item5Cutoff.exhaustion
      (𝓝 (P.toPrimitive.sourcePrefix j f n a x))) :
    let B := P.toPrimitive
    let s := infraredScale D.shell j
    Env (fun u (r : Item5RelativeSourceSlot 1) =>
      let p := r.atAnchor u
      r.weight κ (b/2) s s u * ‖B.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ)
      (ENNReal.ofReal S) := by
  intro B s
  let tags : Set (Option ℕ) := ∅
  have hTag : P.OrdinaryEndpointBudget κ₀ (2*b) J tags 0 :=
    ⟨fun h => (Set.notMem_empty _ h).elim, fun _ _ h => (Set.notMem_empty _ h).elim⟩
  have hOcc (F : Item5Cutoff) :
      Env (item5RelativeOccurrenceRow (B.addressRemainder j)
        (D.item5PositiveAddressTransport.remainder B j 1) F
        (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s s) (ENNReal.ofReal S) := by
    have h := (pred P P J F tags hδ hδε le_rfl le_rfl hP hP
      hDiff hTag hTag
        none j (Nat.zero_le j) hj false).2.2.1 B (.inl rfl)
    simpa only [Bool.false_eq_true, false_implies, ite_false, zero_mul, Real.rpow_zero, one_pow,
      one_mul] using h.2
  have hMoving := B.relativeRemainder_env_exhaustion_of_occurrences j 1 hValid
    (D.item5PositiveAddressTransport.remainder B j) κ b s s hτ hOcc
  have hPrefix := B.sourcePrefix_env_of_movingRemainder j 1 κ b s s hsource hMoving
  apply B.twoSourcePrepared_env_of_prefix j (div_nonneg hb (by norm_num)) hInv
  simpa only [show (2 : ℝ) * (b/2) = b by ring] using hPrefix

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

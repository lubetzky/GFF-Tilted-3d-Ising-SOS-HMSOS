-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchFourierSupport
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedMixedPairing
import all TiltedIsing.Impl.Reference.GMT17PrintedTopAnchoring
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementPairings
import all TiltedIsing.Impl.Reference.GMT17PrintedTreeIntegrability
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # One crossing line in a conserving branch test -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

/-- One summable crossing line eliminates the child translation in a Fourier
integral. The other incoming momenta may be correlated. In particular, two
slots of a line internal to the child can carry opposite momenta from the
same integration variable, and retained momenta can be held fixed. -/
theorem printedBranchDistinguishedPacket_hasSum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (b : Packet 1) (a : Momentum) (P : X → Momentum)
    (hP : Measurable P) (g : X → ℂ) (hg : Integrable g μ) :
    HasSum (fun x : Position => packetAt b x *
      ∫ k, positionCharacter (a - P k) x * g k ∂μ)
      (∫ k, b.density (wrapMomentum (a - P k)) * g k ∂μ) := by
  let F (x : Position) (k : X) :=
    packetAt b x * (positionCharacter (a - P k) x * g k)
  have hchar (x : Position) : Continuous (fun p : Momentum => positionCharacter (a - p) x) := by
    unfold positionCharacter
    fun_prop
  have hnorm (x : Position) (k : X) : ‖F x k‖ = ‖packetAt b x‖ * ‖g k‖ := by
    simp only [F, norm_mul, norm_positionCharacter_eq_one, one_mul]
  have hInt (x : Position) : Integrable (F x) μ :=
    (hg.norm.const_mul ‖packetAt b x‖).mono'
      (aestronglyMeasurable_const.mul
        (((hchar x).measurable.comp hP).aestronglyMeasurable.mul hg.aestronglyMeasurable))
      (ae_of_all μ fun k => (hnorm x k).le)
  have hSum : Summable (fun x : Position => ∫ k, ‖F x k‖ ∂μ) := by
    simpa only [hnorm, integral_const_mul] using
      (packetAt_summable_norm b).mul_right (∫ k, ‖g k‖ ∂μ)
  have hRows (k : X) :
      (∑' x : Position, F x k) = b.density (wrapMomentum (a - P k)) * g k := by
    simpa only [F, mul_assoc] using
      ((printedBranchPacket_hasSum_modulated b (a - P k)).mul_right (g k)).tsum_eq
  have h := hasSum_integral_of_summable_integral_norm hInt hSum
  simp only [hRows] at h
  refine h.congr_fun fun x => ?_
  exact (integral_const_mul (packetAt b x) (fun k => positionCharacter (a - P k) x * g k)).symm

/-- With the distinguished fast line oriented out of the translated child,
the eliminated momentum and every remaining incoming momentum stay in the
receiving shell's active modes. The formula retains the prescribed
external momenta and the phases from the two endpoints of the line. -/
theorem printedBranchDistinguishedFast_hasSum_on_conservingSupport
    {X : Type*} [MeasurableSpace X] {n J : ℕ}
    (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (c : Fin (n + 1) → Fin 4) (u U : Position)
    (μ : Measure X) (P : X → FreeMomenta n) (hP : Measurable P)
    (g : X → ℂ) (hg : Integrable g μ)
    (hs : ∀ k, g k ≠ 0 → ∀ i, P k i ∈ allowedModes J) :
    let K (k : X) := torusConservingMomenta c (P k)
    let b := printedPreparedFastPacket J hJ z hz (c 0)
    let F (k : X) := positionCharacter (-(K k 0)) (u - U) * b.density (K k 0) * g k
    HasSum (fun x : Position =>
      dressedLine J z (x + u, c 0) (U, c 0) *
        ∫ k, ((∏ i, fermiPhase (c i) x) *
          (∏ i : Fin n, positionCharacter (-(P k i)) x)) * g k ∂μ)
      (∫ k, F k ∂μ) ∧ Integrable F μ ∧
      ∀ k, F k ≠ 0 → ∀ i, K k i ∈ allowedModes J := by
  intro K b F
  let b' := translatedInnerPacket (positiveLineAsFirstPacket J hJ z hz (c 0)) (u - U)
  let a := ∑ i, fermiPoint (c i)
  have hp : Measurable (fun k => ∑ i, P k i) := by fun_prop
  constructor
  · change HasSum _ (∫ k, b'.density (wrapMomentum (a - ∑ i, P k i)) * g k ∂μ)
    refine (printedBranchDistinguishedPacket_hasSum μ b' a (fun k => ∑ i, P k i) hp g hg).congr_fun
      fun x => ?_
    have hphase (k : X) : positionCharacter (a - ∑ i, P k i) x =
        (∏ i, fermiPhase (c i) x) * ∏ i : Fin n, positionCharacter (-(P k i)) x := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, positionCharacter_add_momentum,
        positionCharacter_sum_momenta, positionCharacter_sum_momenta]
      rfl
    simp only [hphase, b', packetAt_translatedInnerPacket, ← add_sub_assoc,
      positiveLineAsFirstPacket_at]
  · refine ⟨?_, ?_⟩
    · obtain ⟨C, hC⟩ := b.smooth.continuous.bounded_above_of_compact_support b.hasCompactSupport
      have hK : Measurable K := (measurable_torusConservingMomenta c).comp hP
      have hAt : Measurable (fun x => K x 0) := (measurable_pi_apply 0).comp hK
      have hChar : Continuous (fun p : Momentum => positionCharacter (-p) (u - U)) := by
        unfold positionCharacter
        fun_prop
      exact (hg.norm.const_mul C).mono'
        (((hChar.measurable.comp hAt).mul (b.smooth.continuous.measurable.comp hAt)
          |>.aestronglyMeasurable).mul hg.aestronglyMeasurable)
        (ae_of_all μ fun k => by
          simp only [F, norm_mul, norm_positionCharacter_eq_one, one_mul]
          exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    intro k hk
    refine Fin.cases ?_ (fun i => ?_)
    · exact b.supported (fun h => hk (by simp [F, h]))
    · exact hs k (fun h => hk (by simp [F, h])) i

/-- Every connected pairing of a branching parent has a line crossing
from the specified child to a different child, including when the specified
child is the original anchor. Self-contractions cannot be chosen as that
line. -/
theorem pairingGraph_exists_crossing {α V : Type*} [Nontrivial V]
    (vertex : α → V) (pairs : List (α × α))
    (hc : (pairingGraph vertex pairs).reachableSetoid = ⊤) (r : V) :
    ∃ e ∈ pairs, (vertex e.1 = r ∧ vertex e.2 ≠ r) ∨
      (vertex e.2 = r ∧ vertex e.1 ≠ r) := by
  obtain ⟨s, hrs⟩ := exists_ne r
  have hreach : (pairingGraph vertex pairs).Reachable r s := by
    change (pairingGraph vertex pairs).reachableSetoid r s
    rw [hc]
    trivial
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact (hrs rfl).elim
  | cons h _ =>
    obtain ⟨e, he, he₁ | he₂⟩ := pairingGraph_adj_mem vertex pairs h
    · exact ⟨e, he, Or.inl ⟨he₁.1.symm, he₁.2 ▸ h.ne.symm⟩⟩
    · exact ⟨e, he, Or.inr ⟨he₂.1.symm, he₂.2 ▸ h.ne.symm⟩⟩

end TiltedIsing.Impl.Reference.GMT17Printed

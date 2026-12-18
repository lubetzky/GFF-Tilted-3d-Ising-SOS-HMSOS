-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedMixedPairing
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedMixedPairing
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedPlacement
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
import all TiltedIsing.Impl.Reference.GMT17PrintedTopAnchoring
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopFourier
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Incoming Fourier support from one translated fast leg -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory UnitAddTorus TiltedIsing.Impl.RG
open scoped ContDiff

private noncomputable local instance branchCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

private local instance branchCircleHaar : Measure.IsAddHaarMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

private local instance branchCircleProbability : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Summing a translated shell packet against a Fourier character
evaluates its density at the periodic conserving momentum. -/
theorem printedBranchPacket_hasSum_modulated (b : Packet 1) (k : Momentum) :
    HasSum (fun x : Position => packetAt b x * positionCharacter k x)
      (b.density (wrapMomentum k)) := by
  let q : Fin 2 → ℝ := ![k.1 / (2 * Real.pi), k.2 / (2 * Real.pi)]
  let t : UnitAddTorus (Fin 2) := fun i => (q i : UnitAddCircle)
  have hs : Summable (mFourierCoeff (packetTorus b)) := by
    rw [show mFourierCoeff (packetTorus b) = fun x => packetAt b (x 0, x 1) from
      funext (packetTorus_coeff b)]
    exact ((finTwoArrowEquiv ℤ).summable_iff).mpr (packetAt_summable_norm b).of_norm
  have hv : packetTorus b t = b.density (wrapMomentum k) :=
    preparedParent_densityPeriodization_eq_wrap b.density b.smooth (packetUnit_zero b) k
  have hh := hasSum_mFourier_series_apply_of_summable (f := packetTorus b) hs t
  rw [hv] at hh
  apply ((finTwoArrowEquiv ℤ).hasSum_iff).mp
  refine hh.congr_fun fun x => ?_
  have hchar := topHorizontal_fourier_character (-x) q
  rw [neg_neg] at hchar
  have hp : (2 * Real.pi) • (q 0, q 1) = k := by
    apply Prod.ext <;> simp [q] <;> field_simp [Real.pi_ne_zero]
  change mFourier x t =
    positionCharacter (-((2 * Real.pi) • (q 0, q 1))) (-x 0, -x 1) at hchar
  rw [hp] at hchar
  have hc : mFourier x t = positionCharacter k (x 0, x 1) := by
    simpa only [positionCharacter, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_mul,
      mul_neg, neg_neg] using hchar
  change packetAt b (x 0, x 1) * positionCharacter k (x 0, x 1) =
    mFourierCoeff (packetTorus b) x * mFourier x t
  rw [packetTorus_coeff, hc]

/-- The translated fast line fixes one incoming momentum of a branch
child once all other incoming plane waves are specified. The modulus
and the Fermi phases are those of the printed conserving test. -/
theorem printedBranchFastLeg_hasSum_on_conservingMomentum {n J : ℕ}
    (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (c : Fin (n + 1) → Fin 4) (k : FreeMomenta n) (u U : Position) :
    let b := printedPreparedFastPacket J hJ z hz (c 0)
    let K := torusConservingMomenta c k 0
    HasSum (fun x : Position =>
      dressedLine J z (x + u, c 0) (U, c 0) * (fermiPhase (c 0) x *
        ∏ i : Fin n, (fermiPhase (c i.succ) x * positionCharacter (-k i) x)))
      (positionCharacter (-K) (u - U) * b.density K) := by
  intro b K
  let B := translatedInnerPacket (positiveLineAsFirstPacket J hJ z hz (c 0)) (u - U)
  let p := (∑ i : Fin (n + 1), fermiPoint (c i)) - ∑ i, k i
  change HasSum _ (B.density (wrapMomentum p))
  refine (printedBranchPacket_hasSum_modulated B p).congr_fun fun x => ?_
  have hp : positionCharacter p x =
      fermiPhase (c 0) x * ∏ i : Fin n, (fermiPhase (c i.succ) x * positionCharacter (-k i) x) := by
    rw [show p = fermiPoint (c 0) + ∑ i : Fin n, (fermiPoint (c i.succ) - k i) by
      simp only [p, Fin.sum_univ_succ, Finset.sum_sub_distrib]
      abel,
      positionCharacter_add_momentum, positionCharacter_sum_momenta]
    simp only [sub_eq_add_neg, positionCharacter_add_momentum, fermiPhase]
  rw [hp, show packetAt B x = packetAt (positiveLineAsFirstPacket J hJ z hz (c 0))
      (x + (u - U)) from packetAt_translatedInnerPacket _ _ _,
    ← add_sub_assoc, positiveLineAsFirstPacket_at]

/-- Integrate a distinguished translated packet together with all the
other incoming packets at a fixed valence. Only the distinguished
packet supplies the lattice summability. Each other leg retains its
own Fourier density, so the conserving tuple lies on the actual
joint incoming support. -/
theorem printedBranchPacketProduct_hasSum {n : ℕ}
    (b : Packet 1) {l : Fin n → ℕ} (g : ∀ i, Packet (l i)) (a : Momentum) :
    let B : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹
    HasSum (fun x : Position => packetAt b x * positionCharacter a x * ∏ i, packetAt (g i) x)
      (∫ k : FreeMomenta n, b.density (wrapMomentum (a - ∑ i, k i)) *
        ∏ i, (B * (g i).density (k i))) := by
  intro B
  let v (i : Fin n) (p : Momentum) := B * (g i).density p
  let F (x : Position) (k : FreeMomenta n) :=
    packetAt b x * positionCharacter (a - ∑ i, k i) x * ∏ i, v i (k i)
  let M (k : FreeMomenta n) := ∏ i, ‖v i (k i)‖
  have hm (i : Fin n) : Integrable (fun p => ‖v i p‖) := by
    exact (((g i).smooth.continuous.integrable_of_hasCompactSupport
      (g i).hasCompactSupport).const_mul B).norm
  have hM : Integrable M := Integrable.fintype_prod hm
  have hnorm (x : Position) (k : FreeMomenta n) : ‖F x k‖ = ‖packetAt b x‖ * M k := by
    simp only [F, M, norm_mul, norm_positionCharacter_eq_one, mul_one, norm_prod]
  have hcontinuous (x : Position) : Continuous (F x) := by
    unfold F v
    have hchar : Continuous (fun k : FreeMomenta n => positionCharacter (a - ∑ i, k i) x) := by
      unfold positionCharacter
      fun_prop
    exact (continuous_const.mul hchar).mul
      (continuous_finsetProd _ fun i _ => continuous_const.mul
        ((g i).smooth.continuous.comp (continuous_apply i)))
  have hInt (x : Position) : Integrable (F x) :=
    (hM.const_mul ‖packetAt b x‖).mono' (hcontinuous x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => (hnorm x k).le)
  have hSum : Summable (fun x : Position => ∫ k, ‖F x k‖) := by
    simpa only [hnorm, integral_const_mul] using
      (packetAt_summable_norm b).mul_right (∫ k, M k)
  have hs := hasSum_integral_of_summable_integral_norm hInt hSum
  have hrows (k : FreeMomenta n) :
      (∑' x : Position, F x k) = b.density (wrapMomentum (a - ∑ i, k i)) * ∏ i, v i (k i) :=
    ((printedBranchPacket_hasSum_modulated b (a - ∑ i, k i)).mul_right _).tsum_eq
  simp only [hrows] at hs
  refine hs.congr_fun fun x => ?_
  have hf (k : FreeMomenta n) : F x k =
      (packetAt b x * positionCharacter a x) *
        ∏ i, (positionCharacter (-(k i)) x * v i (k i)) := by
    simp only [F, sub_eq_add_neg, ← Finset.sum_neg_distrib, positionCharacter_add_momentum,
      positionCharacter_sum_momenta, Finset.prod_mul_distrib]
    ring
  simp only [hf, integral_const_mul]
  congr 1
  rw [integral_fintype_prod_volume_eq_prod (fun i (p : Momentum) => positionCharacter (-p) x * v i p)]
  apply Finset.prod_congr rfl
  intro i _
  simp only [packetAt, v, B]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by ring

/-- The incoming Fourier integral for the translated fast leg and its
other packets is supported on conserving momenta in the receiving
shell's active modes. The remaining packets may use narrower cutoffs. -/
theorem printedBranchFastProduct_hasSum_on_conservingSupport {n J : ℕ}
    (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (c : Fin (n + 1) → Fin 4) {l : Fin n → ℕ} (hl : ∀ i, J ≤ l i)
    (g : ∀ i, Packet (l i)) (u U : Position) :
    let B : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹
    let b := printedPreparedFastPacket J hJ z hz (c 0)
    let K := torusConservingMomenta c
    let F (k : FreeMomenta n) := positionCharacter (-K k 0) (u - U) * b.density (K k 0) *
      ∏ i, (B * (g i).density (k i))
    HasSum (fun x : Position =>
      dressedLine J z (x + u, c 0) (U, c 0) * ((∏ i, fermiPhase (c i) x) *
        ∏ i, packetAt (g i) x)) (∫ k, F k) ∧
      ∀ k, F k ≠ 0 → ∀ i, K k i ∈ allowedModes J := by
  intro B b K F
  let b' := translatedInnerPacket (positiveLineAsFirstPacket J hJ z hz (c 0)) (u - U)
  constructor
  · change HasSum _ (∫ k : FreeMomenta n, b'.density
      (wrapMomentum ((∑ i, fermiPoint (c i)) - ∑ i, k i)) * ∏ i, (B * (g i).density (k i)))
    refine (printedBranchPacketProduct_hasSum b' g (∑ i, fermiPoint (c i))).congr_fun fun x => ?_
    have hp : positionCharacter (∑ i, fermiPoint (c i)) x = ∏ i, fermiPhase (c i) x :=
      positionCharacter_sum_momenta _ _
    rw [hp, show packetAt b' x = packetAt (positiveLineAsFirstPacket J hJ z hz (c 0))
        (x + (u - U)) from packetAt_translatedInnerPacket _ _ _,
      ← add_sub_assoc, positiveLineAsFirstPacket_at, mul_assoc]
  · intro k hk
    refine Fin.cases ?_ (fun i => ?_)
    · apply b.supported
      intro h
      exact hk (by simp [F, h])
    · change k i ∈ allowedModes J
      apply positiveAllowedModes_subset hJ (hl i)
      apply (g i).supported
      intro h
      have hv : (∏ j, (B * (g j).density (k j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, mul_zero])
      exact hk (by simp [F, hv])

end TiltedIsing.Impl.Reference.GMT17Printed

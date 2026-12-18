-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMatchedDiagonal
public import TiltedIsing.Impl.Reference.W4MarkedWickDep
import all TiltedIsing.Impl.Reference.PlaneCanonicalKinetic
import Mathlib.Tactic

/-! # Signed positive-order Wick fibres for the matched Route B comparison -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At a positive ordinary order, the matched Wick fibre is the signed
native retained-subset probe with the edge factor at the marked root.
The lattice series carries the ordinary factorial exactly once. -/
theorem routeB_wickFibreValue_positive_hasSum_signedProbes_of_matchedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (j r : ℕ) (hr : 0 < r) (t : Fin 2)
    {I : Fin (r+1) → Type} [∀ v, Countable (I v)] (deg : ∀ v, I v → ℕ)
    (col : ∀ v l, Fin (deg v l) → Bool × Bool) (dirs : ∀ v l, Fin (deg v l) → List (Fin 2))
    (src : Fin (r+1) → ℕ) (keep : Fin 1 → Σ v, Fin (src v))
    (U : ∀ v l, VectorMeasure ((Fin (deg v l) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
    (a : ∀ v, I v → ℂ) (ha : ∀ v l, v ≠ 0 → a v l = 1) :
    let D := packet7C3SelectedChart P i
    let d (v : Fin (r+1)) := if v = 0 then (nativeDivisor D g j)⁻¹ else 1
    let V (v) (l : I v) := (a v l * d v^(deg v l / 2)) • (U v l).map (fermionRestrict (deg v l) (src v))
    let z := nativeStepRatio D g
    let G := sourceRGShellPairing D (criticalComplexShells D z true j)
    let α : Fin 2 → Fin 4 := ![jetBlackLabel t, jetWhiteLabel t]
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D t)
    let amp : ℂ := (Real.sqrt ((packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let probe (l : ∀ v, I v) (K : NativePositionRetainedSubset (fun v => deg v (l v)) (fun v => col v (l v))) :=
      routeBPlaneOutgoingProbe D g w (j+1) amp K.colors (K.directions (fun v => dirs v (l v)))
        (K.coefficient (nativePositionShellGeometryP D g j) 0 (fun v => dirs v (l v)) keep (fun v => U v (l v)) d 1)
    ‖z j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
    ∀ {κ ρ σ c₁ cΓ : ℝ} (_S : JetKernelTreeShellControl G κ σ c₁ cΓ) (J B : JetKernel D.shell.p),
      let Jv := markedKernel J B r
      0 < κ → 0 < ρ → (∀ v, (Jv v).FiniteAt κ ρ σ) →
      (∀ v, (Jv v).ExactMomentumSupport (jetEnlargedSamplingRadius D j)) →
      (∀ v, (Jv v).ReferenceFlavorNeutral) → (∀ v l, 2 ≤ deg v l) → (∀ v l, Even (deg v l)) →
      (∀ v, PlaneLeafSymbolInv D (deg v) (col v) (dirs v) (V v) j
        (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) (Jv v)) →
      (∀ v, PlaneLabelSizeData D (deg v) (dirs v) (V v) (2 * infraredScale D.shell j)) →
      (∀ v l, PlaneFlavourNeutral D (col v l) ∨ V v l = 0) →
      PlaneHintAtDep P i j deg col dirs V g 0 0 1 →
      (∀ (l : ∀ v, I v) (K : {K : NativePositionRetainedSubset
        (fun v => deg v (l v)) (fun v => col v (l v)) // 0 < K.pairs}),
        PlaneHistoryMass D g j K.val 0 (fun v => dirs v (l v)) (fun v => U v (l v)) 1) →
      Summable (fun l => ∑ K : {K : NativePositionRetainedSubset
        (fun v => deg v (l v)) (fun v => col v (l v)) // 0 < K.pairs}, ‖a 0 (l 0) * probe l K.val‖) →
      HasSum (fun l => -(nativeDivisor D g (j+1) * (a 0 (l 0) *
        ∑ K : {K : NativePositionRetainedSubset
          (fun v => deg v (l v)) (fun v => col v (l v)) // 0 < K.pairs}, probe l K.val)))
        ((r.factorial : ℂ)⁻¹ * wickFibreValue G (markedKernel J B) α 0 r) := by
  classical
  intro D d V z G α w amp probe hz hdiv κ ρ σ c₁ cΓ S J B Jv hκ hρ hJ hSupp hNeu hDeg
    hEven hLeaf hSize hFlavor hHint hMass hAbs
  let instV : ∀ v l, IsFiniteMeasure (V v l).variation := fun _ _ => complexMeasure_isFiniteMeasure_variation _
  let fac (n : ℕ) : ℂ := packet7C3SeedPhysicalFactor D n
  let term (l : ∀ v, I v)
      (K : {K : NativePositionRetainedSubset (fun v => deg v (l v)) (fun v => col v (l v)) // 0 < K.pairs}) :=
    planeTerm D g j (m := 0) fac (fun v => col v (l v)) (fun v => V v (l v))
      (fun v => dirs v (l v)) α 0 0 1 K.val
  let N : ℂ := r.factorial
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hTerm (l : ∀ v, I v) (K : {K : NativePositionRetainedSubset
      (fun v => deg v (l v)) (fun v => col v (l v)) // 0 < K.pairs}) :
      N⁻¹ * term l K = -(nativeDivisor D g (j+1) * (a 0 (l 0) * probe l K.val)) := by
    have hA (v : Fin (r+1)) : a v (l v) = if v = 0 then a 0 (l 0) else 1 := by
      by_cases hv : v = 0
      · subst v
        simp
      · simpa only [ite_eq_right hv] using ha v (l v) hv
    let instU : ∀ v, IsFiniteMeasure (U v (l v)).variation := fun _ => complexMeasure_isFiniteMeasure_variation _
    let coeff := K.val.coefficient (nativePositionShellGeometryP D g j) 0
      (fun v => dirs v (l v)) keep (fun v => U v (l v)) d 1
    have hFinite : IsFiniteMeasure coeff.variation := complexMeasure_isFiniteMeasure_variation _
    have H := @routeB_weightedPlaneTerm_eq_signedOutgoingProbe D g j t (a 0 (l 0)) hz hdiv
      r (fun v => deg v (l v)) src (fun v => col v (l v)) K.val
      (fun v => dirs v (l v)) keep (fun v => U v (l v)) instU (hMass l K)
      (K.val.trim (fun v => dirs v (l v)) (m := 1) le_rfl) hFinite
    have hV : (fun v => V v (l v)) = fun v =>
        ((if v = 0 then a 0 (l 0) else 1) * d v^(deg v (l v) / 2)) •
          (U v (l v)).map (fermionRestrict (deg v (l v)) (src v)) := by
      funext v
      dsimp only [V]
      rw [hA v]
    simpa only [term, fac, probe, hV, d, α, w, amp, N] using H
  have hAbsTerm : Summable (fun l => ∑ K, ‖term l K‖) := by
    have hNorm (l : ∀ v, I v) : (∑ K, ‖term l K‖) =
        (‖N‖ * ‖nativeDivisor D g (j+1)‖) * (∑ K :
          {K : NativePositionRetainedSubset (fun v => deg v (l v)) (fun v => col v (l v)) // 0 < K.pairs},
          ‖a 0 (l 0) * probe l K.val‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro K _
      have h := congrArg (fun x : ℂ => N * x) (hTerm l K)
      rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul] at h
      rw [h, norm_mul, norm_neg, norm_mul, mul_assoc]
    exact (hAbs.mul_left _).congr (fun l => (hNorm l).symm)
  have hActive (v : Fin 2) : momentumNorm (D.A ((0 : Fin 2 → ℝ × ℝ) v)) <
      2 * infraredScale D.shell j := by
    simp only [Pi.zero_apply, map_zero, momentumNorm, Prod.fst_zero, Prod.snd_zero, zero_pow
      (by decide : 2 ≠ 0), add_zero, Real.sqrt_zero]
    exact mul_pos (by norm_num) (div_pos D.shell.dStar.property (by positivity))
  have hCons : (∑ v, infraredPhysicalMomenta D.shell.p α 0 v) = 0 :=
    diagonalQuadratic_conserves D t 0
  have H := hasSum_branch_labels_branching_flav_dep P i z j deg col dirs V hr
    (hz.trans_lt (by norm_num)) (hU := instV) hDeg hEven Jv S hκ hρ hJ hSupp hNeu fac
    hLeaf hSize α 0 hActive hCons g rfl hz 0 1 one_ne_zero hHint
    (fun l v => hFlavor v (l v)) hAbsTerm G rfl
  have hFibre : (∑' Dd : JetKernelOneStepColorDatum (r+1),
      (JetKernel.oneStepColorContraction G (r+1) Dd Jv).symbol 1 α 0) =
        wickFibreValue G (markedKernel J B) α 0 r := by
    cases r with
    | zero => omega
    | succ r => rfl
  rw [hFibre] at H
  refine (H.mul_left N⁻¹).congr_fun fun l => ?_
  change _ = N⁻¹ * ∑ K, term l K
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun K _ => (hTerm l K).symm)

end TiltedIsing.Impl.Reference.Packet7R1

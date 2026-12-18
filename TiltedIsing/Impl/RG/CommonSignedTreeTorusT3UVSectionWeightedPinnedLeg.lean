-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedLiftColumn
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedOuterReceiveCorrelated
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPinnedLegNorm
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionCovarianceRows
import Mathlib.Tactic

/-! # A weighted bound for the actual pinned receiving leg

The outgoing column is the periodized physical external profile and the receiver column is the
section resolvent. These adapters combine their site-correlated bounds for the actual history
receiving matrix. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The rooted exponential profile on the finite torus section. -/
@[expose] noncomputable def uvSectionOwnerProfileWeight (T : RGTorusShape) (root : HexCoord)
    (a sc c₀ : ℝ) (x : X[T]) : ℝ :=
  Real.exp (a * Real.sqrt (sc *
    (TiltedIsing.Impl.RG.Packet3.uvSectionOwnerDist T root x + c₀)))

/-- The weighted zero-jet receiver columns, summed over the four labels at each actual site. -/
@[expose] noncomputable def uvPinnedReceiverProfile {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Q[T]) (C J : Matrix (Fin m) (Fin m) ℂ)
    (root : HexCoord) (a sc c₀ : ℝ) (α : JetLeg) : ℝ :=
  ∑ j : Fin (2 * G.sitePairs),
    uvSectionOwnerProfileWeight T root a sc c₀ (G.sites j).1 *
      ∑ w : Fin 2, ‖uvFieldNativeSection_receive ix C J
        ((if (G.sites j).2 then jetWhiteLabel w else jetBlackLabel w,
          JetMultiIndex.zero), torusFirstStepModeQuotientEquiv T (G.sites j).1) (α, 0)‖

/-- At one actual outgoing site, the exponential weight of the physical lift column is the
site-root weight times the selected member's weighted external-profile mass. -/
theorem uvActualOutgoingSite_weighted_column_le_of_externalMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (r : ℝ) (root : HexCoord)
    {a sc c₀ M : ℝ} (hr : r ≠ 0) (ha : 0 ≤ a) (hsc : 0 ≤ sc) (hc₀ : 0 ≤ c₀)
    (hExt : firstStepTorusWeightedNorm Γ[T] (a * Real.sqrt sc)
      (torusFirstStepActualExternalQuotientValue (T := T) cut G.twist 0) ≤ M)
    (c : Fin 2) (j : Fin (2 * G.sitePairs)) :
    (∑ i : Fin (Fintype.card X[T]),
      (uvSectionOwnerProfileWeight T root a sc c₀ (rgBerezinCoordinateIndex T i) /
        uvSlotKappa T c) *
        ‖(physicalTorusUVSiteLift cut G.twist r G.sites
            (physicalTorusOuterWordVector (i, c))) j *
          physicalT3OuterOutgoingSiteUnit T G.twist
            (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
            (G.sites j).2‖) ≤
      if (G.sites j).2 = decide (c = 0) then
        M * uvSectionOwnerProfileWeight T root a sc c₀ (G.sites j).1 else 0 := by
  classical
  let W (x : X[T]) := uvSectionOwnerProfileWeight T root a sc c₀ x
  let v (i : Fin (Fintype.card X[T])) :=
    physicalTorusUVSiteLift cut G.twist r G.sites (physicalTorusOuterWordVector (i, c))
  by_cases hout : (G.sites j).2 = decide (c = 0)
  · have hcol :
      (∑ i : Fin (Fintype.card X[T]), W (rgBerezinCoordinateIndex T i) *
        ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist
          (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
          (G.sites j).2‖) ≤
        uvSlotKappa T c * W (G.sites j).1 * M := by
      fin_cases c
      · have hout' : (G.sites j).2 = true := by simpa using hout
        have hc := uvLiftColumnMass_white_weighted_le_of_actualExternalMass
          cut G.twist hr ha hsc hc₀ hExt root G.sites j hout'
        change (∑ i : Fin (Fintype.card X[T]),
          Real.exp (a * Real.sqrt (sc * (uvSectionOwnerDist T root
            (rgBerezinCoordinateIndex T i) + c₀))) *
            ‖(physicalTorusUVSiteLift cut G.twist r G.sites (whiteVector i)) j *
              physicalT3OuterOutgoingSiteUnit T G.twist
                (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
                (G.sites j).2‖) ≤
          uvSlotKappa T 0 * Real.exp (a * Real.sqrt
            (sc * (uvSectionOwnerDist T root (G.sites j).1 + c₀))) * M
        simpa [uvSlotKappa] using hc
      · have hout' : (G.sites j).2 = false := by simpa using hout
        have hc := uvLiftColumnMass_black_weighted_le_of_actualExternalMass
          cut G.twist hr ha hsc hc₀ hExt root G.sites j hout'
        change (∑ i : Fin (Fintype.card X[T]),
          Real.exp (a * Real.sqrt (sc * (uvSectionOwnerDist T root
            (rgBerezinCoordinateIndex T i) + c₀))) *
            ‖(physicalTorusUVSiteLift cut G.twist r G.sites (blackVector i)) j *
              physicalT3OuterOutgoingSiteUnit T G.twist
                (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
                (G.sites j).2‖) ≤
          uvSlotKappa T 1 * Real.exp (a * Real.sqrt
            (sc * (uvSectionOwnerDist T root (G.sites j).1 + c₀))) * M
        simpa [uvSlotKappa] using hc
    have hκ : 0 < uvSlotKappa T c := uvSlotKappa_pos T c
    have hdiv :
        (∑ i : Fin (Fintype.card X[T]),
          (W (rgBerezinCoordinateIndex T i) / uvSlotKappa T c) *
            ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist
              (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
              (G.sites j).2‖) =
          (∑ i : Fin (Fintype.card X[T]), W (rgBerezinCoordinateIndex T i) *
            ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist
              (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
              (G.sites j).2‖) / uvSlotKappa T c := by
      calc
        (∑ i : Fin (Fintype.card X[T]),
            (W (rgBerezinCoordinateIndex T i) / uvSlotKappa T c) *
              ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist
                (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
                (G.sites j).2‖) =
            ∑ i : Fin (Fintype.card X[T]),
              (W (rgBerezinCoordinateIndex T i) *
                ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist
                  (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
                  (G.sites j).2‖) / uvSlotKappa T c := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
        _ = (∑ i : Fin (Fintype.card X[T]),
              W (rgBerezinCoordinateIndex T i) *
                ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist
                  (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
                  (G.sites j).2‖) / uvSlotKappa T c := (Finset.sum_div _ _ _).symm
    rw [if_pos hout, hdiv]
    apply (div_le_iff₀ hκ).2
    nlinarith [hcol]
  · have hzero (i : Fin (Fintype.card X[T])) :
      ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist
        (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
        (G.sites j).2‖ = 0 := by
      fin_cases c
      · have hfalse : (G.sites j).2 ≠ true := by simpa using hout
        change ‖(physicalTorusUVSiteLift cut G.twist r G.sites (whiteVector i)) j *
          physicalT3OuterOutgoingSiteUnit T G.twist
            (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
            (G.sites j).2‖ = 0
        rw [uvLiftEntry_white_norm cut G.twist hr G.sites i j, if_neg hfalse]
      · have hfalse : (G.sites j).2 ≠ false := by simpa using hout
        change ‖(physicalTorusUVSiteLift cut G.twist r G.sites (blackVector i)) j *
          physicalT3OuterOutgoingSiteUnit T G.twist
            (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
            (G.sites j).2‖ = 0
        rw [uvLiftEntry_black_norm cut G.twist hr G.sites i j, if_neg hfalse]
    have hs : (∑ i : Fin (Fintype.card X[T]),
        (W (rgBerezinCoordinateIndex T i) / uvSlotKappa T c) *
          ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist
            (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
            (G.sites j).2‖) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hzero i]
      ring
    have hL : (∑ i : Fin (Fintype.card X[T]),
        (uvSectionOwnerProfileWeight T root a sc c₀ (rgBerezinCoordinateIndex T i) /
          uvSlotKappa T c) *
          ‖(physicalTorusUVSiteLift cut G.twist r G.sites
            (physicalTorusOuterWordVector (i, c))) j *
            physicalT3OuterOutgoingSiteUnit T G.twist
              (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
              (G.sites j).2‖) = 0 := by
      simpa only [W, v, physicalTorusOuterWordVector] using hs
    rw [if_neg hout, hL]

/-- The correlated outer-receive estimate turns an outgoing column bound and the matching
weighted receiver profile into a uniform bound for one receiving jet. -/
theorem uvOuterReceive_weighted_pinnedSum_le_of_receiverProfile
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {m d : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (C J : Matrix (Fin m) (Fin m) ℂ)
    (rB rW : ℝ) (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {ι : Type*} [Fintype ι]
    (v : ι → GeneratorSpace d) (weight : ι → ℝ) (hweight : ∀ i, 0 ≤ weight i)
    (W : X[T] → ℝ) (hW : ∀ x, 0 ≤ W x) {M R : ℝ} (hM : 0 ≤ M)
    (b : Bool)
    (hK : ∀ j, ∑ i, weight i *
      ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖ ≤
        if (out j).2 = b then M * W (out j).1 else 0)
    (l : JetLeg × Q[T])
    (hReceiver : ∑ j : Fin (2 * d), W (out j).1 *
      ∑ w : Fin 2, ‖uvFieldNativeSection_receive ix C J
        ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
          torusFirstStepModeQuotientEquiv T (out j).1) l‖ ≤ R) :
    ∑ i, weight i *
      ‖uvFieldNativeSection_outerReceive G ix C J rB rW out (v i) l‖ ≤ M * R := by
  have hcorr := uvOuterReceive_weighted_pinnedSum_correlated_le G ix C J rB rW out v
    weight hweight l
  have hsite (j : Fin (2 * d)) :
      (∑ i, weight i *
        ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖) *
        (∑ w : Fin 2, ‖uvFieldNativeSection_receive ix C J
          ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
            torusFirstStepModeQuotientEquiv T (out j).1) l‖) ≤
        M * (W (out j).1 *
          ∑ w : Fin 2, ‖uvFieldNativeSection_receive ix C J
            ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
              torusFirstStepModeQuotientEquiv T (out j).1) l‖) := by
    by_cases hout : (out j).2 = b
    · have hk := hK j
      rw [if_pos hout] at hk
      calc
        _ ≤ (M * W (out j).1) *
            (∑ w : Fin 2, ‖uvFieldNativeSection_receive ix C J
              ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
                torusFirstStepModeQuotientEquiv T (out j).1) l‖) :=
          mul_le_mul_of_nonneg_right hk
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        _ = _ := by ring
    · have hzero : (∑ i, weight i *
          ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖) = 0 := by
        have hle := hK j
        rw [if_neg hout] at hle
        exact le_antisymm hle (Finset.sum_nonneg fun _ _ => mul_nonneg (hweight _) (norm_nonneg _))
      have hrec : 0 ≤ ∑ w : Fin 2,
          ‖uvFieldNativeSection_receive ix C J
            ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
              torusFirstStepModeQuotientEquiv T (out j).1) l‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      calc
        _ = 0 := by rw [hzero]; simp
        _ ≤ M * (W (out j).1 *
            ∑ w : Fin 2, ‖uvFieldNativeSection_receive ix C J
              ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
                torusFirstStepModeQuotientEquiv T (out j).1) l‖) :=
          mul_nonneg hM (mul_nonneg (hW _) hrec)
  calc
    _ ≤ ∑ j : Fin (2 * d),
        (∑ i, weight i *
          ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖) *
        (∑ w : Fin 2, ‖uvFieldNativeSection_receive ix C J
          ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
            torusFirstStepModeQuotientEquiv T (out j).1) l‖) := hcorr
    _ ≤ ∑ j : Fin (2 * d), M * (W (out j).1 *
        ∑ w : Fin 2, ‖uvFieldNativeSection_receive ix C J
          ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
            torusFirstStepModeQuotientEquiv T (out j).1) l‖) :=
      Finset.sum_le_sum fun j _ => hsite j
    _ ≤ M * R := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hReceiver hM

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

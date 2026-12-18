-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedPinnedLeg
import Mathlib.Tactic

/-! # The weighted mass of the actual pinned receiving leg

The weighted outgoing columns and the actual section receiver profile combine through the
correlated outer-receive bound. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The physical pinned leg has bounded spatial mass when its weighted receiver columns have
bounded mass at every derivative leg. -/
theorem uvPinnedLegNorm_weighted_tsum_le_of_receiverProfile
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (root : HexCoord) {a sc c₀ M R : ℝ} (hr : r ≠ 0)
    (ha : 0 ≤ a) (hsc : 0 ≤ sc) (hc₀ : 0 ≤ c₀)
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hExt : firstStepTorusWeightedNorm Γ[T] (a * Real.sqrt sc)
      (torusFirstStepActualExternalQuotientValue (T := T) cut G.twist 0) ≤ M)
    (hReceiver : ∀ α : JetLeg,
      uvPinnedReceiverProfile G ix (uvNativeSectionCovariance G O ix)
        (uvFieldNativeSectionCompensator (sourceFastSetup S.family S.member) ix)
        root a sc c₀ α ≤ R) :
    (∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
      ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r x) *
        ENNReal.ofReal (uvSectionOwnerProfileWeight T root a sc c₀ x.1)) ≤
      ENNReal.ofReal (2 * Fintype.card JetLeg * M * R) := by
  classical
  let W (x : X[T]) := uvSectionOwnerProfileWeight T root a sc c₀ x
  let C := uvNativeSectionCovariance G O ix
  let J := uvFieldNativeSectionCompensator (sourceFastSetup S.family S.member) ix
  have hW (x : X[T]) : 0 ≤ W x := Real.exp_nonneg _
  have hcolor (c : Fin 2) :
      (∑ i : Fin (Fintype.card X[T]),
        W (rgBerezinCoordinateIndex T i) *
          uvPinnedLegNorm G S O ix cut r
            (rgBerezinCoordinateIndex T i, decide (c = 0))) ≤
        Fintype.card JetLeg * (M * R) := by
    let κc := uvSlotKappa T c
    let weight (i : Fin (Fintype.card X[T])) := W (rgBerezinCoordinateIndex T i) / κc
    let vec (i : Fin (Fintype.card X[T])) :=
      physicalTorusUVSiteLift cut G.twist r G.sites (physicalTorusOuterWordVector (i, c))
    have hweight (i : Fin (Fintype.card X[T])) : 0 ≤ weight i :=
      div_nonneg (hW _) (uvSlotKappa_pos T c).le
    have hK (j : Fin (2 * G.sitePairs)) :
        (∑ i : Fin (Fintype.card X[T]), weight i *
          ‖vec i j * physicalT3OuterOutgoingSiteUnit T G.twist
            (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
            (G.sites j).2‖) ≤
          if (G.sites j).2 = decide (c = 0) then M * W (G.sites j).1 else 0 := by
      simpa only [weight, vec, W] using
        uvActualOutgoingSite_weighted_column_le_of_externalMass G cut r root hr ha hsc hc₀
          hExt c j
    have houter (α : JetLeg) :
        (∑ i : Fin (Fintype.card X[T]), weight i *
          ‖uvFieldNativeSection_outerReceive G ix C J
            (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) G.sites
            (vec i) (α, 0)‖) ≤ M * R := by
      apply uvOuterReceive_weighted_pinnedSum_le_of_receiverProfile G ix C J
        (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) G.sites
        vec weight hweight W hW hM (decide (c = 0)) hK (α, 0) ?_
      simpa [uvPinnedReceiverProfile, W, C, J] using hReceiver α
    have hpin (i : Fin (Fintype.card X[T])) :
        uvPinnedLegNorm G S O ix cut r
          (rgBerezinCoordinateIndex T i, decide (c = 0)) =
        uvPinnedLeg G S O ix cut r (i, c) / uvSlotKappa T c := by
      simpa using uvPinnedLegNorm_label G S O ix cut r ⟨i, c⟩
    have hleg (i : Fin (Fintype.card X[T])) :
        uvPinnedLeg G S O ix cut r (i, c) =
          ∑ α : JetLeg,
            ‖uvFieldNativeSection_outerReceive G ix C J
              (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) G.sites
              (vec i) (α, 0)‖ := by
      simp [uvPinnedLeg, uvNativeFieldHistoryReceiving_eq_outerReceive, C, J,
        physicalTorusOuterWordVector, vec]
    have hsum :
        (∑ i : Fin (Fintype.card X[T]),
          W (rgBerezinCoordinateIndex T i) *
            uvPinnedLegNorm G S O ix cut r
              (rgBerezinCoordinateIndex T i, decide (c = 0))) =
        ∑ α : JetLeg, ∑ i : Fin (Fintype.card X[T]), weight i *
          ‖uvFieldNativeSection_outerReceive G ix C J
            (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) G.sites
            (vec i) (α, 0)‖ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hpin i, hleg i]
      change W (rgBerezinCoordinateIndex T i) *
          ((∑ α : JetLeg,
            ‖uvFieldNativeSection_outerReceive G ix C J
              (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) G.sites
              (vec i) (α, 0)‖) / κc) = _
      calc
        _ = weight i * ∑ α : JetLeg,
              ‖uvFieldNativeSection_outerReceive G ix C J
                (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) G.sites
                (vec i) (α, 0)‖ := by simp [weight, κc]; ring
        _ = ∑ α : JetLeg, weight i *
              ‖uvFieldNativeSection_outerReceive G ix C J
                (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) G.sites
                (vec i) (α, 0)‖ := by rw [Finset.mul_sum]
    rw [hsum]
    calc
      _ ≤ ∑ α : JetLeg, M * R := Finset.sum_le_sum fun α _ => houter α
      _ = Fintype.card JetLeg * (M * R) := by simp
  have hreal :
      (∑ b : Bool, ∑ i : Fin (Fintype.card X[T]),
        W (rgBerezinCoordinateIndex T i) *
          uvPinnedLegNorm G S O ix cut r (rgBerezinCoordinateIndex T i, b)) ≤
        2 * Fintype.card JetLeg * M * R := by
    rw [Fintype.sum_bool]
    have h0 : (∑ i : Fin (Fintype.card X[T]),
        W (rgBerezinCoordinateIndex T i) *
          uvPinnedLegNorm G S O ix cut r (rgBerezinCoordinateIndex T i, true)) ≤
        Fintype.card JetLeg * (M * R) := by simpa using hcolor (0 : Fin 2)
    have h1 : (∑ i : Fin (Fintype.card X[T]),
        W (rgBerezinCoordinateIndex T i) *
          uvPinnedLegNorm G S O ix cut r (rgBerezinCoordinateIndex T i, false)) ≤
        Fintype.card JetLeg * (M * R) := by simpa using hcolor (1 : Fin 2)
    calc
      _ ≤ Fintype.card JetLeg * (M * R) + Fintype.card JetLeg * (M * R) :=
        add_le_add h0 h1
      _ = 2 * Fintype.card JetLeg * M * R := by ring
  have hsplit :
      (∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
        ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r x) *
          ENNReal.ofReal (uvSectionOwnerProfileWeight T root a sc c₀ x.1)) =
        ∑' (x : X[T]), ∑' (b : Bool),
          ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r (x, b)) *
            ENNReal.ofReal (uvSectionOwnerProfileWeight T root a sc c₀ x) :=
      ENNReal.tsum_prod
        (f := fun x b => ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r (x, b)) *
          ENNReal.ofReal (uvSectionOwnerProfileWeight T root a sc c₀ x))
  rw [hsplit]
  simp_rw [tsum_fintype]
  have hmul (x : X[T]) (b : Bool) :
      ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r (x, b)) *
        ENNReal.ofReal (uvSectionOwnerProfileWeight T root a sc c₀ x) =
      ENNReal.ofReal (uvSectionOwnerProfileWeight T root a sc c₀ x *
        uvPinnedLegNorm G S O ix cut r (x, b)) := by
    calc
      _ = ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r (x, b) *
          uvSectionOwnerProfileWeight T root a sc c₀ x) :=
        (ENNReal.ofReal_mul (uvPinnedLegNorm_nonneg _ _ _ _ _ _ _)).symm
      _ = _ := congrArg ENNReal.ofReal (by ring)
  simp_rw [hmul]
  have hconvert :
      (∑ x : X[T], ∑ b : Bool,
        ENNReal.ofReal (uvSectionOwnerProfileWeight T root a sc c₀ x *
          uvPinnedLegNorm G S O ix cut r (x, b))) =
      ENNReal.ofReal (∑ b : Bool, ∑ x : X[T],
        uvSectionOwnerProfileWeight T root a sc c₀ x *
          uvPinnedLegNorm G S O ix cut r (x, b)) := by
    have hb (x : X[T]) :
        (∑ b : Bool, ENNReal.ofReal
          (uvSectionOwnerProfileWeight T root a sc c₀ x *
            uvPinnedLegNorm G S O ix cut r (x, b))) =
        ENNReal.ofReal (∑ b : Bool,
          uvSectionOwnerProfileWeight T root a sc c₀ x *
            uvPinnedLegNorm G S O ix cut r (x, b)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun b _ =>
        mul_nonneg (hW x) (uvPinnedLegNorm_nonneg _ _ _ _ _ _ _))).symm
    have hx :
        (∑ x : X[T], ENNReal.ofReal (∑ b : Bool,
          uvSectionOwnerProfileWeight T root a sc c₀ x *
            uvPinnedLegNorm G S O ix cut r (x, b))) =
        ENNReal.ofReal (∑ x : X[T], ∑ b : Bool,
          uvSectionOwnerProfileWeight T root a sc c₀ x *
            uvPinnedLegNorm G S O ix cut r (x, b)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (hW x) (uvPinnedLegNorm_nonneg _ _ _ _ _ _ _))).symm
    calc
      _ = ∑ x : X[T], ENNReal.ofReal (∑ b : Bool,
          uvSectionOwnerProfileWeight T root a sc c₀ x *
            uvPinnedLegNorm G S O ix cut r (x, b)) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hb x
      _ = ENNReal.ofReal (∑ x : X[T], ∑ b : Bool,
          uvSectionOwnerProfileWeight T root a sc c₀ x *
            uvPinnedLegNorm G S O ix cut r (x, b)) := hx
      _ = ENNReal.ofReal (∑ b : Bool, ∑ x : X[T],
          uvSectionOwnerProfileWeight T root a sc c₀ x *
            uvPinnedLegNorm G S O ix cut r (x, b)) := by
        congr 1
        rw [Finset.sum_comm]
  rw [hconvert]
  have hindex : (∑ b : Bool, ∑ x : X[T],
      uvSectionOwnerProfileWeight T root a sc c₀ x *
        uvPinnedLegNorm G S O ix cut r (x, b)) =
      ∑ b : Bool, ∑ i : Fin (Fintype.card X[T]),
        W (rgBerezinCoordinateIndex T i) *
          uvPinnedLegNorm G S O ix cut r (rgBerezinCoordinateIndex T i, b) := by
    apply Finset.sum_congr rfl
    intro b hb
    simpa only [W, Equiv.apply_symm_apply] using
      (Equiv.sum_comp (rgBerezinCoordinateIndex T).symm
        (fun i => W (rgBerezinCoordinateIndex T i) *
          uvPinnedLegNorm G S O ix cut r (rgBerezinCoordinateIndex T i, b)))
  calc
    _ = ENNReal.ofReal (∑ b : Bool, ∑ i : Fin (Fintype.card X[T]),
        W (rgBerezinCoordinateIndex T i) *
          uvPinnedLegNorm G S O ix cut r (rgBerezinCoordinateIndex T i, b)) :=
      congrArg ENNReal.ofReal hindex
    _ ≤ ENNReal.ofReal (2 * Fintype.card JetLeg * M * R) :=
      ENNReal.ofReal_le_ofReal hreal

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

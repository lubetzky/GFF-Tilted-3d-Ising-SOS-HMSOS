-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRetainedReanchor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionOrderedHistory
import Mathlib.Tactic

/-! # The actual relative mass of a retained physical correction datum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

/-- At the physical correction covariance, the absolute compatible
histories pay the retained alternating contraction of the actual outer
children. The first retained occurrence is the root of the input
estimate, and all fields and source offsets are summed at that root. -/
theorem physicalUVCorrection_colorContraction_relativeMass_of_countedRows
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L M sites y) a₀ c ρm < ⊤)
    (κ : ℝ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (owner : Fin m → Fin (r+1)) (typ : Fin m → Fin 3) (count : Fin (r+1) → ℕ)
    (labels : ∀ i, Fin (count i) ≃ {j : Fin m // owner j = i}) :
    let s := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let pin : Fin d.external := ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩
    let K (z : Fin m → Pt) (i : Fin (r+1)) (α : Fin (d.family.words i).length → JetLeg)
        (x : Fin (d.family.words i).length → Pt) :=
      sourceRGMixedInitialChild w V (d.mask i) α x
        (fun j => (selectedPatchFourierCoord (z (labels i j).val), typ (labels i j).val))
    let history := physicalUVCorrectionColorRow O V w κ d pin owner typ count labels
    (∀ h, Summable (history h)) →
    let row (z : CorrectionRetainedWord pin m) :=
      (s^2)^r * (correctionRetainedWordWeight κ s z *
        ‖jetKernelOneStepAlternatingContraction d.family g.value (K z.2)
          (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)‖)
    Summable row ∧ (∑' z, row z) ≤ ∑ h, ∑' v, history h v := by
  intro s g w pin K history hHistory row
  have hs : 0 < s := div_pos O.shell.dStar.property (by positivity)
  let J := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let mass := correctionRootedHistoryMass d.family g.value K κ s pin
  let a := (s ^ 2) ^ r
  have ha : 0 < a := by unfold a; positivity
  have hMass (u : CorrectionRootedHistories d.family pin m) : a * mass u = history u.2 u.1 := by
    have h := correctionRootedHistoryMass_complete d.family g.value K κ s pin u
    dsimp only at h
    rw [show mass u = _ from h]
    unfold history physicalUVCorrectionColorRow
    change _ = _
    simp only [s, g, K, a, Function.comp_def]
    simp only [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ infraredScale O.shell 0 from hs.le)]
    let z := u.1.1.val
    let out := z ∘ sourceRetainedBlock d.pairs d.external
    let W := Real.exp (κ * Real.sqrt (s * Metric.diam
      (Set.range (rgIntegerDisplacement ∘ Prod.snd ∘ out) ∪
        Set.range (rgIntegerDisplacement ∘ u.1.2))))
    let D := ‖jetKernelOneStepDatumNormalization d.family‖
    let P := ‖jetKernelOneStepInputProduct d.family (K u.1.2) z‖
    let H := ‖renormalizedVertexBBFChannel d.family
      (jetKernelOneStepCovariance g.value (fun k => z (Fin.castAdd d.external k)))
      u.2.1.val u.2.2.val‖
    let X := s ^ jetWordOrder (Prod.fst ∘ out)
    let F := (d.external.factorial : ℝ)
    change a * (X * W / F * (D * (P * H))) = a * W * (D * (X * (P * H)) / F)
    ring
  have hSumScaled : Summable (fun u => a * mass u) := by
    have h : Summable (fun u : J × CorrectionCompleteWord d.pairs pin m => history u.1 u.2) :=
      (summable_prod_of_nonneg (fun u => by
        dsimp only [history, physicalUVCorrectionColorRow]
        positivity)).mpr ⟨hHistory, Summable.of_finite⟩
    exact ((Equiv.prodComm _ _).summable_iff.mpr h).congr fun u => (hMass u).symm
  have hSum : Summable mass := (summable_mul_left_iff ha.ne').mp hSumScaled
  have hK (t : Pt) (marks : Fin m → Pt) (i : Fin (r+1)) (α) (x) :
      ‖K (fun j => marks j + t) i α (fun j => x j + t)‖ = ‖K marks i α x‖ := by
    dsimp only [K, sourceRGMixedInitialChild]
    split_ifs with hmask hempty
    · rw [V.translate]
      simp only [norm_mul, renormalizedLatticeCharacter_norm, mul_one]
    · have hf (u : Pt) : selectedPatchFourierCoord (u + t) =
          selectedPatchFourierCoord u + selectedPatchFourierCoord t := by
        ext <;> simp [selectedPatchFourierCoord, add_comm]
      have ht : selectedPatchFourierCoord (selectedPatchFourierCoord t) = t := by
        ext <;> simp [selectedPatchFourierCoord]
      simpa only [hf, ht, Function.comp_apply, w] using
        norm_movingFirstStepSourceTupleReadout_translate Q Kf L M sites y a₀ c ρm hρm
          hMarked O.shell.p (d.family.words i).length α x
          (fun j => (selectedPatchFourierCoord (marks (labels i j).val), typ (labels i j).val))
          (selectedPatchFourierCoord t)
    · rfl
  have heven (i : Fin (r+1)) : Even (d.family.words i).length := d.length i ▸ d.even i
  have h := correctionAlternatingContraction_relativeMass_le_of_oneRoot d.family heven
    g.value K g.translate hK κ hs pin pin hSum
  refine ⟨h.1.mul_left a, ?_⟩
  change (∑' z, a * _) ≤ _
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left h.2 ha.le).trans_eq ?_
  rw [← tsum_mul_left]
  calc
    _ = ∑' u : CorrectionRootedHistories d.family pin m, history u.2 u.1 :=
      tsum_congr hMass
    _ = ∑' u : J × CorrectionCompleteWord d.pairs pin m, history u.1 u.2 :=
      (Equiv.prodComm (CorrectionCompleteWord d.pairs pin m) J).tsum_eq
        (fun u : J × CorrectionCompleteWord d.pairs pin m => history u.1 u.2)
    _ = _ := by
      rw [Summable.tsum_prod, tsum_fintype]
      have H : Summable (fun u : CorrectionRootedHistories d.family pin m => history u.2 u.1) :=
        hSumScaled.congr hMass
      exact (Equiv.prodComm _ _).summable_iff.mp H

end TiltedIsing.Impl.RG.Packet3


-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRoot
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPeriodization
import Mathlib.Tactic

/-! # Signed images of the original native UV covariance on the packet member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51

noncomputable section

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The native UV covariance at any two lifted slots is the signed sum
of its actual images. On a short displacement, the series with zero
image omitted represents the entry change and has exponentially small
absolute mass. Both assertions use the single supplied packet member. -/
theorem physicalT3_nativeUVEntry_images_on_member
    (support H : ℝ) (hsupport : 0 < support) (hH : 0 < H) :
    ∃ cap > 0,
    ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ), F.shapeConstant ≤ H →
    ∀ {T : RGTorusShape}, T ∈ F.tori →
    ∀ (i : W.weights) (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
      (G : CoefficientRgSampledPhysicalGrid T)
      (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i),
      hf ▸ frame.member = z →
    ∀ (r : ℝ), r ≠ 0 →
    ∀ (a d : Fin (Fintype.card Q[T])) (x w : HexCoord),
      (x : Q[T]) = rgBerezinCoordinateIndex T a →
      (w : Q[T]) = rgBerezinCoordinateIndex T d →
      let C := physicalTorusUVEffectiveSiteCovariance G frame (P.O i z) (P.cut i) r G.sites 0
      let Γ := torusFirstStepModePeriodLattice T
      let image := physicalVacuumNativeSiteImage frame (P.O i z) 0 x w
      Summable (fun γ => ‖image γ‖) ∧ HasSum image (C a d) ∧
      ((let t := torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates w
        momentumNorm (t.1,t.2) ≤ (T.scale : ℝ)/(24*H)) →
        let tail (γ : {γ : Γ // γ ≠ 0}) := image γ.val
        Summable (fun γ => ‖tail γ‖) ∧ HasSum tail (C a d - image 0) ∧
          (∑' γ, ‖tail γ‖) ≤ M * Real.exp (-c * Real.sqrt ((T.scale : ℝ)*(s.val/2)))) := by
  obtain ⟨cp, hcp, hp⟩ := physicalVacuumNativeSiteImage_hasSum_of_supportBound support hsupport
  obtain ⟨cw, hcw, hw⟩ := physicalVacuumNativeEntry_winding_of_supportBound support H hsupport hH
  refine ⟨min cp cw, lt_min hcp hcw, ?_⟩
  intro W s b P hs
  obtain ⟨M, c, hM, hc, hWind⟩ := hw P.C s (hs.trans (min_le_right _ _))
  refine ⟨M, c, hM, hc, ?_⟩
  intro Ξ hΞ F hShape T hT i z G frame hf hz r hr a d x w hx hw C Γ image
  cases frame with
  | mk family member discarded order J q scale hscale =>
    change family = P.fast i at hf
    subst family
    change member = z at hz
    subst member
    let nativeFrame : LastModeMovingCoordinates T G.twist :=
      ⟨P.fast i, z, discarded, order, J, q, scale, hscale⟩
    have hSupport : firstStepFamilyMovingSupportConstant (P.fast i).source ≤ support :=
      (P.support_eq i).le
    have hd : firstStepFamilyMovingSupportConstant (P.fast i).source * (P.fast i).s₀.val ≤ P.d := by
      change firstStepFamilyMovingSupportConstant (P.fast i).source * s.val ≤ P.d
      rw [show firstStepFamilyMovingSupportConstant (P.fast i).source = support from P.support_eq i,
        P.d_eq]
    obtain ⟨hAbs, hSum⟩ := hp s (hs.trans (min_le_left _ _)) G nativeFrame (P.O i z) i.val P.d
      P.d_pos (P.angle i) rfl hSupport rfl (P.chart i z) hd (P.inside i)
      (P.cut i) (P.cut_eq i) (P.sep i) r hr 0 a d x w hx hw
    change Summable (fun γ => ‖image γ‖) at hAbs
    change HasSum image (C a d) at hSum
    refine ⟨hAbs, hSum, ?_⟩
    intro hShort tail
    obtain ⟨hTail, hMass⟩ := hWind F hShape i.val (P.fast i) z (P.O i z) (P.K i)
      rfl hSupport rfl (P.chart i z) (P.covariance_eq i z) T hT G.twist nativeFrame rfl rfl 0 x w hShort
    refine ⟨hTail, hTail.of_norm.hasSum_iff.mpr ?_, hMass⟩
    have hsplit := hSum.summable.tsum_eq_add_tsum_ite 0
    rw [hSum.tsum_eq] at hsplit
    change (∑' γ : {γ : Γ // γ ≠ 0}, image γ.val) = C a d - image 0
    have hIndicator (γ : Γ) : Set.indicator {γ : Γ | γ ≠ 0} image γ =
        if γ = 0 then 0 else image γ := by
      by_cases h : γ = 0 <;> simp [Set.indicator, h]
    exact (tsum_subtype {γ : Γ | γ ≠ 0} image).trans
      ((tsum_congr hIndicator).trans ((eq_sub_iff_add_eq').mpr hsplit.symm))

end

end TiltedIsing.Impl.RG.Packet3

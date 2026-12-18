-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceChartBudget
import TiltedIsing.Impl.RG.TorusFirstTreesLiftComparison
import TiltedIsing.Impl.RG.TorusFirstStepImagePeriodLift

/-! # The regular interaction activity on the physical quotient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Filter
open scoped Classical ENNReal Topology

/-- The regular interaction activity, viewed on the full torus input
carrier. The chosen small lift supplies the coefficient activity. The
strict cutoff is the interaction cutoff in the regular fibre. -/
@[expose] noncomputable def lastModeUV_regularInteractionActivity
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (K pressure a : ℝ) (ha : a ≤ F.cstar)
    (P : RGTorusPattern T) : ℝ≥0∞ :=
  if h : (rgTorusPatternSize P : ℝ) < a * (T.scale : ℝ) then
    lastMode_movingVacuumActiveActivity Q K pressure
      (F.planarLift T hT P (h.trans_le (mul_le_mul_of_nonneg_right ha (by positivity))))
  else 0

/-- The activity charged on an actual regular interaction lift is the
same activity as on the registered lift used in the rooted series. -/
theorem lastModeUV_regularInteractionActivity_eq_of_projectedLift
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (K pressure a : ℝ) (ha : a ≤ F.cstar)
    (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex))
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord))
    (hsmall : (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T P hi) : ℝ) <
      a * (T.scale : ℝ)) :
    lastModeUV_regularInteractionActivity Q hT K pressure a ha
      (torusFirstTrees_projectPlanarPattern T P hi) =
      lastMode_movingVacuumActiveActivity Q K pressure P := by
  let q := torusFirstTrees_projectPlanarPattern T P hi
  let hq := hsmall.trans_le (mul_le_mul_of_nonneg_right ha (by positivity))
  let p := F.planarLift T hT q hq
  obtain ⟨d, hd, _⟩ := torusFirstStep_planarPeriodTranslate_of_liftChart T P p hchart
    ((torusFirstStep_projectPlanarPattern_edges T P hi).symm.trans
      (torusFirstTrees_canonicalLift_edges F T hT ⟨q, hq⟩).symm)
  have heq : P = firstBulkTranslatePattern d.val p :=
    Subtype.ext (Subtype.ext (hd.trans (firstBulkTranslatePattern_set _ _).symm))
  have hsize : rgPlanarPatternSize p = rgPlanarPatternSize P := by
    exact ((congrArg rgPlanarPatternSize heq).trans (torusFirstStep_translatePattern_size _ _)).symm
  have hrelated : rgPlanarTranslationRelated p P := ⟨d.val, hd⟩
  have hsplit := (firstBulkPlanarSplit_eq_of_translation Q p P hrelated).2
  unfold lastModeUV_regularInteractionActivity
  rw [dite_eq_left hsmall]
  change lastMode_movingVacuumActiveActivity Q K pressure p =
    lastMode_movingVacuumActiveActivity Q K pressure P
  simp only [lastMode_movingVacuumActiveActivity, firstTreeThinPatternActivity, hsize, hsplit]

/-- The regular interaction activity has small reserved root mass at
every physical quotient vertex. The constants precede the torus, twist
and finite source support (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUV_regularInteractionActivity_rootMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (K pressure : ℝ) (hp : 0 < pressure) (a : ℝ) (ha : a ≤ F.cstar) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
        (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
        (T : RGTorusShape) (hT : T ∈ F.tori)
        (x : QuotientHexVertex (rgPeriodLattice T.basis)),
        (∑' P, if x ∈ rgTorusPatternSupport P then
          lastModeUV_regularInteractionActivity Q hT K pressure a ha P *
            rootedTreeExpWeight (ENNReal.ofReal (pressure / 16)) (rgTorusPatternSupport P)
          else 0) ≤ ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5))) := by
  obtain ⟨C, c, hC, hc, H⟩ := lastMode_movingVacuum_regularRootedActivity_rate F K pressure hp
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [H] with β H
  intro hβ ξ hξ Q T hT x
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective x.1
  let v : HexVertex := (z, x.2)
  have hx : quotientHex (rgPeriodLattice T.basis) v = x := Prod.ext hz rfl
  let S : Set (RGTorusPattern T) :=
    {P | (rgTorusPatternSize P : ℝ) < F.cstar * (T.scale : ℝ) ∧ x ∈ rgTorusPatternSupport P}
  let f (P : RGTorusPattern T) : ℝ≥0∞ :=
    lastModeUV_regularInteractionActivity Q hT K pressure a ha P *
      rootedTreeExpWeight (ENNReal.ofReal (pressure / 16)) (rgTorusPatternSupport P)
  let e : S ≃ {P : TorusFirstTreesSmallPattern F T // x ∈ rgTorusPatternSupport P.val} :=
    { toFun := fun P => ⟨⟨P.val, P.property.1⟩, P.property.2⟩
      invFun := fun P => ⟨P.val.val, P.val.property, P.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [show (∑' P, if x ∈ rgTorusPatternSupport P then f P else 0) =
      ∑' P : S, f P.val from ?_]
  · rw [← e.symm.tsum_eq]
    have H' := H hβ ξ hξ Q T hT v
    dsimp only at H'
    rw [hx] at H'
    refine (ENNReal.tsum_le_tsum fun P => ?_).trans H'
    unfold f lastModeUV_regularInteractionActivity
    rw [firstTreeExpWeight_ofReal _ (by positivity), rgTorusPatternSupport_card, Nat.cast_mul,
      Nat.cast_ofNat]
    split_ifs
    · exact le_rfl
    · simp
  · rw [tsum_subtype S f]
    apply tsum_congr
    intro P
    by_cases hx' : x ∈ rgTorusPatternSupport P
    · rw [ite_eq_left hx']
      by_cases hP : (rgTorusPatternSize P : ℝ) < F.cstar * (T.scale : ℝ)
      · exact (Set.indicator_of_mem (show P ∈ S from ⟨hP, hx'⟩) f).symm
      · rw [Set.indicator_of_notMem (show P ∉ S from fun h => hP h.1)]
        have hcut : ¬ (rgTorusPatternSize P : ℝ) < a * (T.scale : ℝ) :=
          fun h => hP (h.trans_le (mul_le_mul_of_nonneg_right ha (by positivity)))
        simp [f, lastModeUV_regularInteractionActivity, hcut]
    · rw [ite_eq_right hx', Set.indicator_of_notMem (show P ∉ S from fun h => hx' h.2)]

end TiltedIsing.Impl.Transfer

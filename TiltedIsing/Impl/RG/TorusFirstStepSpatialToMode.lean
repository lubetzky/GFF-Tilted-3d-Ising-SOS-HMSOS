-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSpatialSlowFields
public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistPartial
public import TiltedIsing.Impl.RG.TorusFirstStepSignedColourSwap
import TiltedIsing.Impl.RG.TorusFirstTreesReducedNodeFourierCoefficients
import Mathlib.Tactic

/-! # The exact linear map from spatial outputs to the retained modes -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG

open Grassmann Lozenge Dimers

/-- The numbered embedding of the positive-cutoff mode carrier. -/
noncomputable def torusFirstStepRetainedModeEmbedding (T : RGTorusShape)
    (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Fin (Fintype.card (TorusFirstTreesSlowModeIndex T D y)) ↪
      Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  (Fintype.equivFin (TorusFirstTreesSlowModeIndex T D y)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

private theorem blackFourierWave {T : RGTorusShape} (y : Fin 3 → ℂ)
    (b : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    (torusFirstStepGeneratorColorEquiv n
      (torusFirstStepActualGrassmannFourierEquiv T y
        (blackVector (torusFirstStepBlackModeIndex T b)))).1
        (torusFirstStepCharacterModeIndex T η) = (n : ℂ)⁻¹ * η b := by
  intro n
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  let q := Fintype.card Q
  have hn : q = n :=
    Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  rw [torusFirstTrees_actualGrassmann_blackOccurrenceCoefficient]
  unfold torusFirstTreesSpatialFourierCoefficient torusFirstTreesBlackOccurrenceSpatialKernel
  change ((q : ℂ)⁻¹ * ∑ z : Q,
    η z * if torusFirstStepBlackModeIndex T z = torusFirstStepBlackModeIndex T b
      then 1 else 0) = _
  rw [hn]
  congr 1
  calc
    _ = ∑ z : Q, if z = b then η z else 0 := by simp [mul_ite]
    _ = _ := Fintype.sum_ite_eq' b (fun z => η z)

private theorem whiteFourierWave {T : RGTorusShape} (y : Fin 3 → ℂ)
    (w : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    (torusFirstStepGeneratorColorEquiv n
      (torusFirstStepActualGrassmannFourierEquiv T y
        (whiteVector (torusFirstStepWhiteModeIndex T w)))).2
        (torusFirstStepCharacterModeIndex T η) = torusFirstStepModeGauge y * η (-w) := by
  intro n
  rw [torusFirstTrees_actualGrassmann_whiteOccurrenceCoefficient,
    torusFirstStepModeFourierDualEquiv_apply_eq_spatialSum]
  unfold torusFirstTreesWhiteOccurrenceSpatialKernel
  simp [mul_ite]

/-- Synthesize the original retained Fourier modes from the balanced
position-space outputs. This is an algebraic field substitution and
does not use a spatial-to-mode norm estimate. -/
noncomputable def torusFirstStepSpatialOutputToRetained {T : RGTorusShape} {d : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    GeneratorSpace d →ₗ[ℂ] GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T D.cutoff y)) := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let k := Fintype.card (TorusFirstTreesSlowModeIndex T D.cutoff y)
  let slow := torusFirstStepRetainedModeEmbedding T D.cutoff y
  let η j := (torusFirstStepCharacterModeIndex T).symm (slow j)
  let q j := torusFirstStepModeQuotientEquiv T (out j).1
  let B (v : GeneratorSpace d) (i : Fin k) := (n : ℂ)⁻¹ * (rB : ℂ)⁻¹ *
    ∑ j, if (out j).2 then v j * η i (q j) else 0
  let W (v : GeneratorSpace d) (i : Fin k) := torusFirstStepModeGauge y * (rW : ℂ)⁻¹ *
    ∑ j, if (out j).2 then 0 else v j * η i (-q j)
  let S : GeneratorSpace d →ₗ[ℂ] ((Fin k → ℂ) × (Fin k → ℂ)) :=
    { toFun := fun v => (B v,W v)
      map_add' := by
        intro u v
        apply Prod.ext <;> funext i <;>
          simp only [B,W,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul] <;>
          rw [← mul_add, ← Finset.sum_add_distrib] <;> congr 1 <;>
          apply Finset.sum_congr rfl <;> intro j _ <;> split_ifs <;> simp
      map_smul' := by
        intro c v
        apply Prod.ext <;> funext i <;>
          simp only [B,W,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
            mul_assoc,mul_ite,mul_zero,Finset.mul_sum,RingHom.id_apply] <;>
          apply Finset.sum_congr rfl <;> intro j _ <;> split_ifs <;> ring }
  exact (torusFirstStepGeneratorColorEquiv k).symm.toLinearMap.comp S

private theorem blackModeIndex_symm_site {T : RGTorusShape}
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    (torusFirstStepBlackModeIndex T).symm i =
      torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i) := rfl

private theorem whiteModeIndex_symm_site {T : RGTorusShape}
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    (torusFirstStepWhiteModeIndex T).symm i =
      torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i) := by
  let Γ := rgPeriodLattice T.basis
  have hz : QuotientAddGroup.mk' Γ (honeycombOffset 2) = 0 := by
    rw [show honeycombOffset (2 : Fin 3) = (0 : HexCoord) from rfl,map_zero]
  simp [torusFirstStepWhiteModeIndex,torusFirstStepTranslateEquiv,hz,Γ]

/-- This spatial output map gives exactly the retained part of the
same signed Fourier field as the fast coordinate. In particular its
identity holds for the original generators at all slow zero modes. -/
theorem torusFirstStep_spatialSiteVector_toRetained
    {T : RGTorusShape} {d : ℕ} (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (rB rW : ℝ) (hrB : rB ≠ 0) (hrW : rW ≠ 0)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hsep : 6 * D.cutoff.d.1 <
      ‖liquidRootPlus D.cutoff.weights - liquidRootMinus D.cutoff.weights‖)
    (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :
    let V := torusFirstTreesPhysicalSiteVector T D y rB rW out p
    let S := torusFirstStepSpatialOutputToRetained D y rB rW out
    let slow := torusFirstStepRetainedModeEmbedding T D.cutoff y
    S V.2 = firstStepRetainedGeneratorProjection slow
      (torusFirstStepActualGrassmannFourierEquiv T y (torusFirstStepSignedColourSwap _ V.1)) := by
  intro V S slow
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let k := Fintype.card (TorusFirstTreesSlowModeIndex T D.cutoff y)
  let η j := (torusFirstStepCharacterModeIndex T).symm (slow j)
  let Q := torusFirstStepModeQuotientEquiv T
  have hη j : 0 < torusFirstStepActualModeCutoff D.cutoff y (η j) :=
    ((Fintype.equivFin (TorusFirstTreesSlowModeIndex T D.cutoff y)).symm j).property
  let W v := torusFirstStepGeneratorColorEquiv n
      (torusFirstStepActualGrassmannFourierEquiv T y v)
  have hW₀ i : (W (whiteVector i)).1 = 0 := by
    simp only [W,n,torusFirstStepActualGrassmannFourierEquiv,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.prodCongr_apply,Prod.fst]
    rw [show (torusFirstStepGeneratorColorEquiv (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) (whiteVector i)).1 = 0 by
      funext j
      simp [torusFirstStepGeneratorColorEquiv,whiteVector,Pi.single_apply,Fin.ext_iff,
        show j.val ≠ Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)+i.val by omega],map_zero]
  have hB₀ i : (W (blackVector i)).2 = 0 := by
    simp only [W,n,torusFirstStepActualGrassmannFourierEquiv,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.prodCongr_apply,Prod.snd]
    rw [show (torusFirstStepGeneratorColorEquiv (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) (blackVector i)).2 = 0 by
      funext j
      simp [torusFirstStepGeneratorColorEquiv,blackVector,Pi.single_apply,Fin.ext_iff,
        show Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)+j.val ≠ i.val by omega],map_zero]
  have hW i j : (W (whiteVector i)).2 (slow j) =
      torusFirstStepModeGauge y * η j (-Q (rgBerezinCoordinateIndex T i)) := by
    have h := whiteFourierWave y ((torusFirstStepWhiteModeIndex T).symm i) (η j)
    dsimp only at h
    rw [(torusFirstStepWhiteModeIndex T).apply_symm_apply,
      (torusFirstStepCharacterModeIndex T).apply_symm_apply] at h
    rwa [whiteModeIndex_symm_site] at h
  have hB i j : (W (blackVector i)).1 (slow j) =
      (n : ℂ)⁻¹ * η j (Q (rgBerezinCoordinateIndex T i)) := by
    have h := blackFourierWave y ((torusFirstStepBlackModeIndex T).symm i) (η j)
    dsimp only at h
    rw [(torusFirstStepBlackModeIndex T).apply_symm_apply,
      (torusFirstStepCharacterModeIndex T).apply_symm_apply] at h
    rwa [blackModeIndex_symm_site] at h
  have hs (v : GeneratorSpace d) : (torusFirstStepGeneratorColorEquiv k (S v)) =
      (fun i => (n : ℂ)⁻¹ * (rB : ℂ)⁻¹ *
        ∑ j, if (out j).2 then v j * η i (Q (out j).1) else 0,
      fun i => torusFirstStepModeGauge y * (rW : ℂ)⁻¹ *
        ∑ j, if (out j).2 then 0 else v j * η i (-Q (out j).1)) := by
    unfold S torusFirstStepSpatialOutputToRetained
    simp only [k,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    rfl
  have hp (v : GeneratorSpace n) :
      torusFirstStepGeneratorColorEquiv k
        (firstStepRetainedGeneratorProjection slow (torusFirstStepActualGrassmannFourierEquiv T y v)) =
      ((W v).1 ∘ slow,(W v).2 ∘ slow) := by
    unfold firstStepRetainedGeneratorProjection
    simp only [k,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    rfl
  have hrB' : (rB : ℂ) ≠ 0 := by exact_mod_cast hrB
  have hrW' : (rW : ℂ) ≠ 0 := by exact_mod_cast hrW
  apply (torusFirstStepGeneratorColorEquiv k).injective
  rw [hs,hp]
  obtain ⟨i,j⟩ := p
  fin_cases j
  · have he : V.1 = whiteVector i := by simp [V,torusFirstTreesPhysicalSiteVector]
    rw [he,torusFirstStep_signedColourSwap_white]
    apply Prod.ext
    · funext j
      change (n : ℂ)⁻¹ * (rB : ℂ)⁻¹ *
        (∑ z, if (out z).2 then V.2 z * η j (Q (out z).1) else 0) = (W (-blackVector i)).1 (slow j)
      have h := torusFirstStep_physicalBlackField_sum_wave D y rB rW out i hsep (η j) (hη j)
      have hsum : (∑ z, (if (out z).2 then V.2 z * η j (Q (out z).1) else 0)) =
          ∑ z, V.2 z * η j (Q (out z).1) := by
        apply Finset.sum_congr rfl
        intro z _
        cases hz : (out z).2 <;> simp [V,torusFirstTreesPhysicalSiteVector,hz]
      change (∑ z, V.2 z * η j (Q (out z).1)) = _ at h
      rw [hsum,h]
      simp only [W,map_neg,Prod.fst_neg,Pi.neg_apply]
      change _ = -((W (blackVector i)).1 (slow j))
      rw [hB]
      field_simp <;> rfl
    · funext j
      change torusFirstStepModeGauge y * (rW : ℂ)⁻¹ *
        (∑ z, if (out z).2 then 0 else V.2 z * η j (-Q (out z).1)) = (W (-blackVector i)).2 (slow j)
      have hsum : (∑ z, if (out z).2 then 0 else V.2 z * η j (-Q (out z).1)) = 0 := by
        apply Finset.sum_eq_zero
        intro z _
        cases hz : (out z).2 <;> simp [V,torusFirstTreesPhysicalSiteVector,hz]
      rw [hsum,mul_zero]
      simp only [W,map_neg,Prod.snd_neg,Pi.neg_apply]
      change 0 = -((W (blackVector i)).2 (slow j))
      rw [hB₀]
      simp
  · have he : V.1 = blackVector i := by simp [V,torusFirstTreesPhysicalSiteVector]
    rw [he,torusFirstStep_signedColourSwap_black]
    apply Prod.ext
    · funext j
      change (n : ℂ)⁻¹ * (rB : ℂ)⁻¹ *
        (∑ z, if (out z).2 then V.2 z * η j (Q (out z).1) else 0) = (W (whiteVector i)).1 (slow j)
      have hsum : (∑ z, if (out z).2 then V.2 z * η j (Q (out z).1) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro z _
        cases hz : (out z).2 <;> simp [V,torusFirstTreesPhysicalSiteVector,hz]
      simp [hsum,hW₀]
    · funext j
      change torusFirstStepModeGauge y * (rW : ℂ)⁻¹ *
        (∑ z, if (out z).2 then 0 else V.2 z * η j (-Q (out z).1)) = (W (whiteVector i)).2 (slow j)
      have h := torusFirstStep_physicalWhiteField_sum_wave D y rB rW out i hsep (η j) (hη j)
      have hsum : (∑ z, (if (out z).2 then 0 else V.2 z * η j (-Q (out z).1))) =
          ∑ z, V.2 z * η j (-Q (out z).1) := by
        apply Finset.sum_congr rfl
        intro z _
        cases hz : (out z).2 <;> simp [V,torusFirstTreesPhysicalSiteVector,hz]
      change (∑ z, V.2 z * η j (-Q (out z).1)) = _ at h
      rw [hsum,h,hW]
      field_simp <;> rfl

end TiltedIsing.Impl.RG

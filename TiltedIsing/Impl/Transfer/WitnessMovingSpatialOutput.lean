-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSpatialInsertion
import Mathlib.Tactic

/-! # Spatial field synthesis for the moving retained modes -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Classical RG Grassmann Lozenge Dimers

private theorem characterPairSum {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (χ η : AddChar Q ℂ) :
    (∑ z : Q, χ (-z) * η z) = if χ = η then (Fintype.card Q : ℂ) else 0 := by
  classical
  calc
    _ = ∑ z : Q, (η / χ) z := by
      apply Finset.sum_congr rfl
      intro z _
      rw [AddChar.div_apply, AddChar.map_neg_eq_inv]
      ring
    _ = _ := by
      rw [AddChar.sum_eq_ite]
      have he : η / χ = 0 ↔ χ = η := by
        change η / χ = 1 ↔ χ = η
        rw [div_eq_one, eq_comm]
      simp [he]

/-- Convolution of the ordinary external profile at a black site
reproduces its original Fourier wave on any mode where the exterior multiplier is one. -/
private theorem witnessExternal_blackWave_eq_of_plateau {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (hplateau : torusFirstStepActualExternalSymbol D y 0 η = 1)
    (b : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    (∑ z, torusFirstStepActualExternalQuotientValue D y 0 (z - b) * η z) = η b := by
  classical
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have hcard : Fintype.card Q = n :=
    Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  have hn : (n : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  let f : Q → ℂ := torusFirstStepActualExternalQuotientValue D y 0
  let s := torusFirstStepActualExternalSymbol (T := T) D y 0
  have hs : s η = 1 := hplateau
  have hlocal : (∑ z : Q, f z * η z) = 1 := by
    change (∑ z : Q, ((n : ℂ)⁻¹ * ∑ χ : AddChar Q ℂ, s χ * χ (-z)) * η z) = 1
    calc
      _ = (n : ℂ)⁻¹ * ∑ z : Q, ∑ χ : AddChar Q ℂ, s χ * (χ (-z) * η z) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro χ _
        ring
      _ = (n : ℂ)⁻¹ * ∑ χ : AddChar Q ℂ, s χ * (if χ = η then (Fintype.card Q : ℂ) else 0) := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, characterPairSum]
      _ = 1 := by
        simp [hcard, mul_ite, hs, hn]
  calc
    _ = ∑ z : Q, f z * η (z + b) := by
      apply Fintype.sum_equiv (Equiv.subRight b)
      intro z
      simp [f]
    _ = (∑ z : Q, f z * η z) * η b := by
      rw [Finset.sum_mul]
      simp only [AddChar.map_add_eq_mul, mul_assoc]
    _ = η b := by rw [hlocal, one_mul]

/-- The dual (white) Fourier wave uses the reverse displacement with the
same profile. The identity holds before the common white gauge factor. -/
private theorem witnessExternal_whiteWave_eq_of_plateau {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (hplateau : torusFirstStepActualExternalSymbol D y 0 η = 1)
    (b : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    (∑ z, torusFirstStepActualExternalQuotientValue D y 0 (b - z) * η (-z)) = η (-b) := by
  convert witnessExternal_blackWave_eq_of_plateau D y η hplateau (-b) using 1
  apply Fintype.sum_equiv (Equiv.neg _)
  intro z
  rw [Equiv.neg_apply, neg_sub_neg]

private theorem sum_physicalColour {T : RGTorusShape} {d : ℕ}
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (b : Bool) (f : (HexCoord ⧸ rgPeriodLattice T.basis) → ℂ) :
    (∑ j, if (out j).2 = b then f (out j).1 else 0) = ∑ q, f q := by
  calc
    _ = ∑ p : QuotientHexVertex (rgPeriodLattice T.basis),
        if p.2 = b then f p.1 else 0 :=
      Fintype.sum_equiv out _ _ (fun _ => rfl)
    _ = _ := by
      change (∑ p : ((HexCoord ⧸ rgPeriodLattice T.basis) × Bool),
        if p.2 = b then f p.1 else 0) = _
      calc
        _ = ∑ q : HexCoord ⧸ rgPeriodLattice T.basis,
            ∑ a : Bool, if a = b then f q else 0 := by
          let g (q : (HexCoord ⧸ rgPeriodLattice T.basis) × Bool) :=
            if q.2 = b then f q.1 else 0
          convert Fintype.sum_prod_type g using 1
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext q
          simp
        _ = _ := by cases b <;> simp [Fintype.sum_bool]

/-- The actual balanced black spatial field transforms to the retained
black wave with the spatial colour sign and the balance factor.
Only the value of the exterior multiplier at this mode is used. -/
private theorem witnessPhysicalBlackField_sum_wave_of_plateau {T : RGTorusShape} {d : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (b : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (hη : torusFirstStepActualExternalSymbol D y 0 η = 1) :
    let m := torusFirstStepModeQuotientEquiv T
    (∑ j, (torusFirstTreesPhysicalSiteVector T D y rB rW out (b,0)).2 j * η (m (out j).1)) =
      -(rB : ℂ) * η (m (rgBerezinCoordinateIndex T b)) := by
  intro m
  let p := m (rgBerezinCoordinateIndex T b)
  let E := torusFirstStepActualExternalQuotientValue (T := T) D y 0
  change (∑ j, (if (out j).2 = true then -(rB : ℂ) * E (m (out j).1 - p) else 0) *
    η (m (out j).1)) = _
  let f (q : HexCoord ⧸ rgPeriodLattice T.basis) := -(rB : ℂ) * E (m q - p) * η (m q)
  simp only [ite_mul, zero_mul]
  change (∑ j, if (out j).2 = true then f (out j).1 else 0) = _
  rw [sum_physicalColour out true f]
  calc
    _ = ∑ q, -(rB : ℂ) * E (q-p) * η q := Fintype.sum_equiv m.toEquiv _ _ (fun _ => rfl)
    _ = _ := by
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [witnessExternal_blackWave_eq_of_plateau (T := T) D y η hη p]

/-- The actual balanced white spatial field transforms to the retained
dual Fourier wave. The usual white gauge is restored by the original slow
Fourier change of coordinates, outside this identity. -/
private theorem witnessPhysicalWhiteField_sum_wave_of_plateau {T : RGTorusShape} {d : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (w : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (hη : torusFirstStepActualExternalSymbol D y 0 η = 1) :
    let m := torusFirstStepModeQuotientEquiv T
    (∑ j, (torusFirstTreesPhysicalSiteVector T D y rB rW out (w,1)).2 j * η (-m (out j).1)) =
      (rW : ℂ) * η (-m (rgBerezinCoordinateIndex T w)) := by
  intro m
  let p := m (rgBerezinCoordinateIndex T w)
  let E := torusFirstStepActualExternalQuotientValue (T := T) D y 0
  change (∑ j, (if (out j).2 = false then (rW : ℂ) * E (p - m (out j).1) else 0) *
    η (-m (out j).1)) = _
  let f (q : HexCoord ⧸ rgPeriodLattice T.basis) := (rW : ℂ) * E (p - m q) * η (-m q)
  simp only [ite_mul, zero_mul]
  change (∑ j, if (out j).2 = false then f (out j).1 else 0) = _
  rw [sum_physicalColour out false f]
  calc
    _ = ∑ q, (rW : ℂ) * E (p-q) * η (-q) := Fintype.sum_equiv m.toEquiv _ _ (fun _ => rfl)
    _ = _ := by
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [witnessExternal_whiteWave_eq_of_plateau (T := T) D y η hη p]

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

/-- Synthesize the Fourier modes numbered by an embedding from the balanced
position-space fields. -/
noncomputable def witnessSpatialOutputToEmbedding {T : RGTorusShape} {d : ℕ}
    (y : Fin 3 → ℂ) (rB rW : ℝ) {k : ℕ}
    (slow : Fin k ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    GeneratorSpace d →ₗ[ℂ] GeneratorSpace k := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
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

/-- The exterior multiplier being one on the embedded modes identifies the spatial
field with the restriction of the signed Fourier field (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem witnessSpatialSiteVector_toEmbedding_of_plateau
    {T : RGTorusShape} {d k : ℕ} (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (rB rW : ℝ) (hrB : rB ≠ 0) (hrW : rW ≠ 0)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (slow : Fin k ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (hplateau : ∀ j, torusFirstStepActualExternalSymbol D y 0
      ((torusFirstStepCharacterModeIndex T).symm (slow j)) = 1)
    (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :
    let V := torusFirstTreesPhysicalSiteVector T D y rB rW out p
    let S := witnessSpatialOutputToEmbedding y rB rW slow out
    S V.2 = firstStepRetainedGeneratorProjection slow
      (torusFirstStepActualGrassmannFourierEquiv T y (torusFirstStepSignedColourSwap _ V.1)) := by
  intro V S
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let η j := (torusFirstStepCharacterModeIndex T).symm (slow j)
  let Q := torusFirstStepModeQuotientEquiv T
  have hη j : torusFirstStepActualExternalSymbol D y 0 (η j) = 1 := hplateau j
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
    unfold S witnessSpatialOutputToEmbedding
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    rfl
  have hp (v : GeneratorSpace n) :
      torusFirstStepGeneratorColorEquiv k
        (firstStepRetainedGeneratorProjection slow (torusFirstStepActualGrassmannFourierEquiv T y v)) =
      ((W v).1 ∘ slow,(W v).2 ∘ slow) := by
    unfold firstStepRetainedGeneratorProjection
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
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
      have h := witnessPhysicalBlackField_sum_wave_of_plateau D y rB rW out i (η j) (hη j)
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
      have h := witnessPhysicalWhiteField_sum_wave_of_plateau D y rB rW out i (η j) (hη j)
      have hsum : (∑ z, (if (out z).2 then 0 else V.2 z * η j (-Q (out z).1))) =
          ∑ z, V.2 z * η j (-Q (out z).1) := by
        apply Finset.sum_congr rfl
        intro z _
        cases hz : (out z).2 <;> simp [V,torusFirstTreesPhysicalSiteVector,hz]
      change (∑ z, V.2 z * η j (-Q (out z).1)) = _ at h
      rw [hsum,h,hW]
      field_simp <;> rfl

end TiltedIsing.Impl.Transfer

end

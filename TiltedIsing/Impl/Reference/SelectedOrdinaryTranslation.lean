-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVRestart
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import all TiltedIsing.Impl.Reference.SelectedOrdinaryInversion
import all TiltedIsing.Impl.Reference.C3QuarticBareReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import TiltedIsing.Impl.Reference.C3QuarticShellLogTransport
import Mathlib.Tactic

/-! # Momentum conservation on the actual ordinary receiving history -/

public section

open Filter
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private noncomputable def translationPhase (T : ℝ) (z : ℝ × ℝ) (n : ℤ × ℤ) : ℂ :=
  Complex.exp (referenceDensityTorusRawFourierPhase T n (-z))

private noncomputable def translationWeights (c L T : ℝ) (z : ℝ × ℝ) :
    Fin (4 * irDim c L) → ℂ :=
  chargeWeight (fun a => translationPhase T z ((irEquiv c L).symm a).1.val)

/-- Translation on both field blocks by the characters of the retained position probes.
The physical mode mesh is unchanged. The length `T` is in the position units of the
coefficient pairing. -/
noncomputable def nativeOrdinaryTranslate (c L T : ℝ) (z : ℝ × ℝ) :
    Alg (irDim c L) →ₐ[ℂ] Alg (irDim c L) :=
  torus (translationWeights c L T z)

private theorem translationPhase_ne_zero (T : ℝ) (z : ℝ × ℝ) (n : ℤ × ℤ) :
    translationPhase T z n ≠ 0 := Complex.exp_ne_zero _

private theorem translationPhase_conserve (T : ℝ) (z : ℝ × ℝ) (a d k : ℤ × ℤ) :
    translationPhase T z a * (translationPhase T z d)⁻¹ *
      translationPhase T z k * (translationPhase T z (a-d+k))⁻¹ = 1 := by
  simp only [translationPhase, ← Complex.exp_neg, ← Complex.exp_add]
  rw [← Complex.exp_zero]
  congr 1
  simp only [referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum,
    referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

private theorem nativeOrdinaryTranslate_phiMode (c L T : ℝ) (z : ℝ × ℝ)
    (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    nativeOrdinaryTranslate c L T z (phiMode c L p n w) =
      (if p then translationPhase T z n else (translationPhase T z n)⁻¹) •
        phiMode c L p n w := by
  unfold phiMode
  split
  · simp only [nativeOrdinaryTranslate, translationWeights, phi, torus_gen, chargeWeight_phi,
      Equiv.symm_apply_apply]
  · rw [map_zero, smul_zero]

private theorem nativeOrdinaryTranslate_vertex (P : GMT20Parameters)
    (profile : GMT20NativeUVProfile) (v : GMT20NativePotential)
    (g : ℂ) (L T : ℝ) (z : ℝ × ℝ) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    nativeOrdinaryTranslate b L T z (gmt20NativeUVVertex P profile v g L N) =
      gmt20NativeUVVertex P profile v g L N := by
  intro b
  let field p n w := if profile.cutoff P L N n = 0 then 0 else phiMode b L p n w
  have hfield (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      nativeOrdinaryTranslate b L T z (field p n w) =
        (if p then translationPhase T z n else (translationPhase T z n)⁻¹) •
          field p n w := by
    unfold field
    split
    · rw [map_zero, smul_zero]
    · exact nativeOrdinaryTranslate_phiMode b L T z p n w
  change nativeOrdinaryTranslate b L T z ((g / (L : ℂ)^6) •
    ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L,
      v.fourier (adaptedMode L a - adaptedMode L d) •
        (field true a 1 * field false d 1 * field true k (-1) * field false (a-d+k) (-1))) =
    (g / (L : ℂ)^6) • ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L,
      v.fourier (adaptedMode L a - adaptedMode L d) •
        (field true a 1 * field false d 1 * field true k (-1) * field false (a-d+k) (-1))
  simp only [map_smul, map_sum, map_mul, hfield, Bool.false_eq_true, ite_false, ite_true,
    smul_mul_smul_comm, translationPhase_conserve, one_smul]

private theorem nativeOrdinaryTranslate_restrict (b c L T : ℝ) (z : ℝ × ℝ)
    (hsub : irModes c L ⊆ irModes b L) (X : Alg (irDim b L)) :
    nativeOrdinaryTranslate c L T z (gmt20NativeRestrictModes b c L X) =
      gmt20NativeRestrictModes b c L (nativeOrdinaryTranslate b L T z X) := by
  change ((nativeOrdinaryTranslate c L T z).comp (gmt20NativeRestrictModes b c L)) X =
    ((gmt20NativeRestrictModes b c L).comp (nativeOrdinaryTranslate b L T z)) X
  apply DFunLike.congr_fun
  apply ExteriorAlgebra.hom_ext
  apply (Pi.basisFun ℂ (Fin (4 * irDim b L))).ext
  intro k
  rw [← single_eq_basisFun]
  change nativeOrdinaryTranslate c L T z (gmt20NativeRestrictModes b c L (gen k)) =
    gmt20NativeRestrictModes b c L (nativeOrdinaryTranslate b L T z (gen k))
  obtain ⟨a,p,rfl⟩ | ⟨a,p,rfl⟩ := phi_or_xi k
  · let mode := (irEquiv b L).symm a
    have he : phiMode b L p mode.1.val mode.2 = gen (phiIdx a p) := by
      rw [phiMode, dite_eq_left mode.1.property]
      change gen (phiIdx ((irEquiv b L) mode) p) = _
      rw [show irEquiv b L mode = a from (irEquiv b L).apply_symm_apply a]
    rw [← he, restrictModes_phiMode b c L hsub, nativeOrdinaryTranslate_phiMode,
      nativeOrdinaryTranslate_phiMode, map_smul, restrictModes_phiMode b c L hsub]
  · rw [nativeRestrictModes_xi, map_zero]
    simp only [nativeOrdinaryTranslate, torus_gen, map_smul, nativeRestrictModes_xi, smul_zero]

private theorem nativeOrdinaryTranslate_quadratic (c L T : ℝ) (z : ℝ × ℝ)
    (ν : ℤˣ → ℂ) (d : ℤˣ → ℂ × ℂ) :
    nativeOrdinaryTranslate c L T z (localQuadratic c L ν d) = localQuadratic c L ν d := by
  simp only [localQuadratic, map_smul, map_sum, map_mul, nativeOrdinaryTranslate_phiMode,
    Bool.false_eq_true, ite_false, ite_true, smul_mul_smul_comm,
    mul_inv_cancel₀ (translationPhase_ne_zero T z _), one_smul]

private theorem nativeOrdinaryTranslate_integral (c L T : ℝ) (z : ℝ × ℝ)
    (C : Fin (irDim c L) → ℂ) (V : Alg (irDim c L)) :
    nativeOrdinaryTranslate c L T z (partialWick C (expTrunc (substitute V))) =
      partialWick C (expTrunc (substitute (nativeOrdinaryTranslate c L T z V))) := by
  unfold nativeOrdinaryTranslate translationWeights
  simp only [charge_partialWick _ (fun _ => translationPhase_ne_zero _ _ _),
    expTrunc, map_sum, map_smul, map_pow, charge_substitute]

private theorem nativeOrdinaryTranslate_log (c L T : ℝ) (z : ℝ × ℝ)
    (V : Alg (irDim c L)) :
    nativeOrdinaryTranslate c L T z (logNormalized V) =
      logNormalized (nativeOrdinaryTranslate c L T z V) :=
  (packet7C3_logNormalized_torus _ V).symm

private theorem nativeOrdinaryTranslate_uvLog (P : GMT20Parameters)
    (profile : GMT20NativeUVProfile) {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (v : GMT20NativePotential) (g : ℂ) (N : ℤ) (T : ℝ) (z : ℝ × ℝ)
    (hb : c ≤ gmt20NativeUVRadius N) :
    let W := logNormalized (gmt20NativeUVWeight P profile c v g L N)
    nativeOrdinaryTranslate c L T z W = W := by
  intro W
  let b := gmt20NativeUVRadius N
  have hsub : irModes c L ⊆ irModes b L := by
    intro n hn
    by_contra hm
    exact (not_lt_of_ge (hb.trans (le_planeNorm_of_not_mem_irModes
      (hc.trans_le hb) hL hm))) (Finset.mem_filter.mp hn).2
  let V := gmt20NativeUVVertex P profile v g L N
  let C := gmt20NativeUVCovariance P profile c L N
  let Y := partialWick C (expTrunc (substitute V))
  change nativeOrdinaryTranslate c L T z (logNormalized (gmt20NativeRestrictModes b c L Y)) =
    logNormalized (gmt20NativeRestrictModes b c L Y)
  have hf : nativeOrdinaryTranslate b L T z Y = Y := by
    dsimp only [Y]
    rw [nativeOrdinaryTranslate_integral, nativeOrdinaryTranslate_vertex]
  rw [nativeOrdinaryTranslate_log, nativeOrdinaryTranslate_restrict b c L T z hsub Y, hf]

private theorem nativeOrdinaryTranslate_shellInput_of_fixed (P : GMT20Parameters) (c L T : ℝ)
    (z : ℝ × ℝ) (ζ : ℂ) (V : Alg (irDim c L)) (hV : nativeOrdinaryTranslate c L T z V = V) :
    nativeOrdinaryTranslate c L T z (gmt20NativeShellInput P c L ζ V) =
      gmt20NativeShellInput P c L ζ V := by
  unfold gmt20NativeShellInput
  rw [show ∀ u Y, nativeOrdinaryTranslate c L T z (rescaleEven u Y) =
      rescaleEven u (nativeOrdinaryTranslate c L T z Y) from fun u Y => charge_rescale _ u Y,
    map_sub, hV, nativeOrdinaryTranslate_quadratic]

private theorem nativeOrdinaryTranslate_potential_of_restart (P : GMT20Parameters)
    (profile : GMT20NativeUVProfile) (c L T : ℝ) (v : GMT20NativePotential) (g : ℂ) (z : ℝ × ℝ)
    (hV : nativeOrdinaryTranslate c L T z (gmt20NativeUVRestart P profile c v g L) =
      gmt20NativeUVRestart P profile c v g L) (j : ℕ) :
    let V := gmt20NativePotential P profile c v g j L
    nativeOrdinaryTranslate c L T z V = V := by
  induction j with
  | zero => exact hV
  | succ j ih =>
    let V₀ := gmt20NativePotential P profile c v g j
    let ζ := P.scalarRatio (limitLocalValues c V₀)
    let X := gmt20NativeShellInput P c L ζ (V₀ L)
    have hx : nativeOrdinaryTranslate c L T z X = X :=
      nativeOrdinaryTranslate_shellInput_of_fixed P c L T z ζ _ ih
    simp only [gmt20NativePotential.eq_2]
    change nativeOrdinaryTranslate c L T z
      (logNormalized (partialWick (P.shellCovariance c L j ζ) (expTrunc (substitute X)))) = _
    rw [nativeOrdinaryTranslate_log, nativeOrdinaryTranslate_integral, hx]

/-- The actual prepared native history is translation invariant at every depth.
This uses the signed coordinates of the finite UV removal, then the neutral
contractions of each ordinary native shell. -/
theorem selectedOrdinaryInput_translate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      ∀ (L : ℝ), 0 < L → 1 ≤ (c/2)*L →
        ∀ (j : ℕ) (ζ : ℂ) (T : ℝ) (z : ℝ × ℝ),
          let X := gmt20NativeShellInput Q c L ζ
            (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j L)
          nativeOrdinaryTranslate c L T z X = X := by
  let l := s.val / (4 * (1 + b * s.val))
  let K := Set.Icc l (1 / 2)
  have hl : 0 < l := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hpos : K ⊆ Set.Ioi 0 := fun _ hw => hl.trans_le hw.1
  obtain ⟨γ,hγ,H⟩ := nativeOrdinaryUVRestart_coord_tendsto_and_hasSum_on_compact K isCompact_Icc hpos
  have hs : 0 < s.val^2 := pow_pos s.property 2
  refine ⟨γ * s.val^2, mul_pos hγ hs, ?_⟩
  intro i g hg D Q c L hL hSide j ζ T z X
  have hcK : c/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hc : 0 < c := by
    have h := (packet7C3_selectedTopCarrier D).1
    linarith only [h]
  have hg' : ‖g / (Q.discriminant : ℂ)‖ < γ :=
    (norm_selected_div_discriminant_le P i g).trans_lt ((div_lt_iff₀ hs).mpr hg)
  let V := gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L
  let Z (N : ℤ) := logNormalized (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N)
  have hInv : nativeOrdinaryTranslate c L T z V = V :=
    algHom_invariant_of_coord_tendsto (nativeOrdinaryTranslate c L T z) V Z
      (fun S => (H D hcK L hL hSide g hg' S).1)
      ((eventually_le_nativeUVRadius c).mono fun N hN =>
        nativeOrdinaryTranslate_uvLog Q packet7C3UVProfile hc hL packet7Gaussian g N T z hN)
  exact nativeOrdinaryTranslate_shellInput_of_fixed Q c L T z ζ _
    (nativeOrdinaryTranslate_potential_of_restart Q packet7C3UVProfile c L T packet7Gaussian g z hInv j)

/-- Every nonzero retained coordinate of an invariant native input is a
translation-invariant test of the restored relative word. -/
theorem nativeOrdinaryTranslate_neutral_of_coord_ne_zero (c L T : ℝ) (X : Alg (irDim c L))
    (hX : ∀ z, nativeOrdinaryTranslate c L T z X = X) (u : Finset (Fin (4*irDim c L)))
    (hu : ∀ i ∈ u, InPhiBlock i) (h : (basis _).coord u X ≠ 0) :
    ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1 := by
  intro z
  have he (l : Fin (4*irDim c L)) (hl : l ∈ u) :
      nativeCenteredRetainedTranslation c L T z l = translationWeights c L T z l := by
    obtain ⟨a,p,rfl⟩ | ⟨a,p,rfl⟩ := phi_or_xi l
    · rw [nativeCenteredRetainedTranslation_phiIdx, translationWeights, chargeWeight_phi]
      cases p
      · simp [translationPhase, ← Complex.exp_neg, referenceDensityTorusRawFourierPhase]
        ring_nf
      · rfl
    · exact (notInPhi a p (hu _ hl)).elim
  have hf := congrArg ((basis _).coord u) (hX z)
  change (basis _).repr (torus (translationWeights c L T z) X) u = _ at hf
  rw [repr_torus] at hf
  rw [Finset.prod_congr rfl he]
  apply mul_right_cancel₀ h
  simpa only [one_mul, Module.Basis.coord_apply] using hf

end TiltedIsing.Impl.Reference.Packet7R1

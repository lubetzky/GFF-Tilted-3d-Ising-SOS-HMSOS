-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSpatial
public import TiltedIsing.Impl.RG.FirstStepFamilyData
public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
import TiltedIsing.Impl.RG.FirstStepFamilyExternalPeriodization
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import TiltedIsing.Impl.RG.TorusFirstTreesReducedNodeFourierCoefficients
import Mathlib.Tactic

/-! # Planar exterior convolution in the physical sampled ultraviolet readout -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped Classical

/-- The smooth planar exterior kernel in the gauge of the sampled mode
quotient. Period lifts in this kernel carry the same twist as the fast
lines (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledUVExteriorLine {ι : Type*}
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (z : ι)
    (y : Fin 3 → ℂ) (x : HexCoord) : ℂ :=
  (torusFirstStepOrientationCharacter y x)⁻¹ * K.externalKernel z x

private theorem sampledUVExteriorLine_norm {ι : Type*}
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (z : ι)
    (y : Fin 3 → ℂ) (x : HexCoord) :
    ‖hmsosSampledUVExteriorLine K z y x‖ = ‖K.externalKernel z x‖ := by
  rw [hmsosSampledUVExteriorLine, norm_mul, norm_inv,
    torusFirstStepOrientationCharacter_norm, inv_one, one_mul]

/-- The sampled exterior line keeps the selected planar family's
weighted absolute mass bound, uniformly over twist. -/
theorem hmsosSampledUVExteriorLine_weightedMass {ι : Type*}
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (z : ι)
    (y : Fin 3 → ℂ) :
    let f (x : HexCoord) := firstIntegrationSpatialWeight C.externalExponent x *
      ‖hmsosSampledUVExteriorLine K z y x‖
    Summable f ∧ (∑' x, f x) ≤ C.externalMass := by
  simp only [sampledUVExteriorLine_norm]
  exact ⟨K.external_summable z, K.external_mass z⟩

private theorem sampledUVExteriorLine_summable {ι : Type*}
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (z : ι)
    (y : Fin 3 → ℂ) :
    Summable (fun x => ‖hmsosSampledUVExteriorLine K z y x‖) := by
  apply (hmsosSampledUVExteriorLine_weightedMass K z y).1.of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro x
  apply le_mul_of_one_le_left (norm_nonneg _)
  exact Real.one_le_exp (mul_nonneg C.externalExponent_pos.le (Real.sqrt_nonneg _))

private theorem sampledUVExterior_negative_wave {T : RGTorusShape}
    (y : Fin 3 → ℂ) (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (x : HexCoord) :
    (torusFirstStepOrientationCharacter y x)⁻¹ *
      η (x : HexCoord ⧸ torusFirstStepModePeriodLattice T) =
      Complex.exp (-Complex.I *
        (momentumPairing (torusFirstStepActualModeMomentum y η) (x.1, x.2) : ℂ)) := by
  have h := congrArg Inv.inv (torusFirstStep_actualMode_planeWave y η x)
  simp only [← Complex.exp_neg, mul_inv, AddChar.map_neg_eq_inv, inv_inv] at h
  simpa only [neg_mul] using h.symm

/-- The smooth exterior multiplier of the sampled member on the actual
Fourier grid. The first-step exterior profile is the same one as in the
matched physical chart. The character fixes the gauge on every spatial
translate (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVExteriorLine_tsum_eq_multiplier {ι : Type*}
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (z : ι)
    (cut : TorusFirstStepCutoff)
    (hext : ∀ k, K.externalMultiplier z k =
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k)
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    (∑' x : HexCoord, hmsosSampledUVExteriorLine K z y x *
        η (x : HexCoord ⧸ torusFirstStepModePeriodLattice T)) =
      K.externalMultiplier z (torusFirstStepActualModeMomentum y η) := by
  let p := torusFirstStepActualModeMomentum y η
  let w := cut.cutoff.weights
  let d := 2 * cut.cutoff.d.val
  have hd : 0 < d := mul_pos (by norm_num) cut.cutoff.d.property
  have hsmall := cut.externalSupportInsideFourierBoundary
  have hkernel (x : HexCoord) :
      K.externalKernel z x = firstIntegrationExternalKernel w cut.profile.toFun d 0 x := by
    rw [K.external_fourier, firstStepFamily_periodicExternal_fourier w cut.profile.support hd hsmall]
    simp only [Fin.val_zero, pow_zero, one_mul]
    exact congrArg (fun f => normalizedFourierInverse f x) (funext hext)
  have hs : Summable (fun x => ‖firstIntegrationExternalKernel w cut.profile.toFun d 0 x‖) := by
    simpa only [sampledUVExteriorLine_norm, hkernel] using sampledUVExteriorLine_summable K z y
  have hp := torusFirstStepActualModeMomentum_mem y η
  calc
    _ = ∑' x : HexCoord, firstIntegrationExternalKernel w cut.profile.toFun d 0 x *
        Complex.exp (-Complex.I * (momentumPairing p (x.1, x.2) : ℂ)) := by
      apply tsum_congr
      intro x
      rw [hmsosSampledUVExteriorLine, mul_comm _ (K.externalKernel z x), hkernel]
      rw [mul_assoc, sampledUVExterior_negative_wave]
    _ = _ := by
      rw [hext, firstStepFamilyPeriodicExternal,
        firstStepFamily_centered_eq_on_square _
          (firstStepFamily_external_zero_boundary w cut.profile.support hd hsmall) p hp]
      simpa only [Fin.val_zero, pow_zero, one_mul] using
        firstStepExternalKernel_lattice_fourier cut 0 hsmall hs p hp

private theorem sampledUVSiteReadout_colour
    (T : RGTorusShape) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (v : GeneratorSpace (torusFirstStepSiteCount T)) :
    let k := Fintype.card (hmsosStoppedSlow T y P)
    let s := (Fintype.equivFin (hmsosStoppedSlow T y P)).symm
    let f := torusFirstStepActualGrassmannFourierEquiv T y
    let c := torusFirstStepGeneratorColorEquiv (torusFirstStepSiteCount T) (f v)
    torusFirstStepGeneratorColorEquiv k (hmsosSampledUVSiteReadout T y P v) =
      (c.1 ∘ Subtype.val ∘ s, c.2 ∘ Subtype.val ∘ s) := by
  intro k s f c
  unfold hmsosSampledUVSiteReadout firstStepRetainedGeneratorProjection
  change (torusFirstStepGeneratorColorEquiv k)
    ((torusFirstStepGeneratorColorEquiv k).symm
      (c.1 ∘ Subtype.val ∘ s, c.2 ∘ Subtype.val ∘ s)) = _
  exact (torusFirstStepGeneratorColorEquiv k).apply_symm_apply _

private theorem sampledUVSiteFourier_black
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (b : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    let n := torusFirstStepSiteCount T
    let v := torusFirstStepGeneratorColorEquiv n
      (torusFirstStepActualGrassmannFourierEquiv T y (blackVector (torusFirstStepBlackModeIndex T b)))
    v.1 (torusFirstStepCharacterModeIndex T η) = (n : ℂ)⁻¹ * η b ∧ v.2 = 0 := by
  intro n v
  constructor
  · dsimp only [v]
    rw [torusFirstTrees_actualGrassmann_blackOccurrenceCoefficient]
    unfold torusFirstTreesSpatialFourierCoefficient torusFirstTreesBlackOccurrenceSpatialKernel
    rw [Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm]
    congr 1
    simp [mul_ite]
  · change ((torusFirstStepGeneratorColorEquiv n)
      ((torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (blackVector (torusFirstStepBlackModeIndex T b)))).2 = 0
    rw [torusFirstStepActualGrassmannFourierEquiv_eq_colorwise,
      blackVector, torusFirstStepColorwiseGeneratorMap_black]
    funext i
    have hi : ¬n + i.val < Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) := by
      change ¬n + i.val < n
      omega
    simp [torusFirstStepGeneratorColorEquiv, hi]

private theorem sampledUVSiteFourier_white
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (w : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    let n := torusFirstStepSiteCount T
    let v := torusFirstStepGeneratorColorEquiv n
      (torusFirstStepActualGrassmannFourierEquiv T y (whiteVector (torusFirstStepWhiteModeIndex T w)))
    v.2 (torusFirstStepCharacterModeIndex T η) = torusFirstStepModeGauge y * η (-w) ∧ v.1 = 0 := by
  intro n v
  constructor
  · dsimp only [v]
    rw [torusFirstTrees_actualGrassmann_whiteOccurrenceCoefficient,
      torusFirstStepModeFourierDualEquiv_apply_eq_spatialSum]
    simp [torusFirstTreesWhiteOccurrenceSpatialKernel, mul_ite]
  · change ((torusFirstStepGeneratorColorEquiv n)
      ((torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (whiteVector (torusFirstStepWhiteModeIndex T w)))).1 = 0
    rw [torusFirstStepActualGrassmannFourierEquiv_eq_colorwise,
      whiteVector, torusFirstStepColorwiseGeneratorMap_white]
    funext i
    have hi : i.val < Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) := i.isLt
    simp [torusFirstStepGeneratorColorEquiv, hi]

/-- On the moving retained grid, the readout of a black or white
occurrence equals its absolutely summable planar exterior convolution
followed by the same readout. The black field translates by the
displacement and the white field by its negative in the quotient
coordinates. The physical exterior symbol is one on positive-cutoff
modes, even at zeros of the bare symbol (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSiteReadout_eq_exteriorConvolution {ι : Type*}
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (z : ι)
    (cut : TorusFirstStepCutoff)
    (hext : ∀ k, K.externalMultiplier z k =
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k)
    (P : PhysicalDispersionSetup)
    (hplateau : ∀ k, physicalDispersionCutoff P k ≠ 0 → K.externalMultiplier z k = 1)
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (q : HexCoord ⧸ torusFirstStepModePeriodLattice T) (colour : Bool) :
    let Γ := torusFirstStepModePeriodLattice T
    let U := hmsosSampledUVSiteReadout T y P
    let v (x : HexCoord) := if colour then
      blackVector (torusFirstStepBlackModeIndex T (q + (x : HexCoord ⧸ Γ)))
      else whiteVector (torusFirstStepWhiteModeIndex T (q - (x : HexCoord ⧸ Γ)))
    U (v 0) = U (∑' x, hmsosSampledUVExteriorLine K z y x • v x) := by
  intro Γ U v
  let n := torusFirstStepSiteCount T
  let f := hmsosSampledUVExteriorLine K z y
  have hf := sampledUVExteriorLine_summable K z y
  have hv (x : HexCoord) : ‖v x‖ = 1 := by
    cases colour <;> simp [v, blackVector, whiteVector, Pi.norm_single]
  have hsum : Summable (fun x => f x • v x) := by
    have hnorm : (fun x => ‖f x • v x‖) = fun x => ‖f x‖ := by
      funext x
      rw [norm_smul, hv, mul_one]
    exact (hnorm.symm ▸ hf).of_norm
  let k := Fintype.card (hmsosStoppedSlow T y P)
  let g := (torusFirstStepGeneratorColorEquiv k).toLinearMap.comp U
  let a := g.toContinuousLinearMap
  change U (v 0) = U (∑' x, f x • v x)
  apply (torusFirstStepGeneratorColorEquiv k).injective
  change a (v 0) = a (∑' x, f x • v x)
  let a₀ := (ContinuousLinearMap.fst ℂ (Fin k → ℂ) (Fin k → ℂ)).comp a
  let a₁ := (ContinuousLinearMap.snd ℂ (Fin k → ℂ) (Fin k → ℂ)).comp a
  have hs₀ : Summable (fun x => f x • a₀ (v x)) := by
    simpa only [map_smul, ContinuousLinearMap.comp_apply] using a₀.summable hsum
  have hs₁ : Summable (fun x => f x • a₁ (v x)) := by
    simpa only [map_smul, ContinuousLinearMap.comp_apply] using a₁.summable hsum
  have hcolour (x : HexCoord) := sampledUVSiteReadout_colour T y P (v x)
  let i (j : Fin k) : hmsosStoppedSlow T y P := (Fintype.equivFin _).symm j
  let η (j : Fin k) := (torusFirstStepCharacterModeIndex T).symm (i j).val
  have hmul (j : Fin k) :
      (∑' x, f x * η j (x : HexCoord ⧸ Γ)) = 1 :=
    (hmsosSampledUVExteriorLine_tsum_eq_multiplier K z cut hext T y (η j)).trans
      (hplateau _ (i j).property.ne')
  have hb (x : HexCoord) (j : Fin k) : a₀ (v x) j =
      if colour then (n : ℂ)⁻¹ * η j (q + (x : HexCoord ⧸ Γ)) else 0 := by
    change (torusFirstStepGeneratorColorEquiv k (U (v x))).1 j = _
    rw [hcolour x]
    change ((torusFirstStepGeneratorColorEquiv n
      (torusFirstStepActualGrassmannFourierEquiv T y (v x))).1 (i j).val) = _
    rw [← (torusFirstStepCharacterModeIndex T).apply_symm_apply (i j).val]
    cases colour
    · simpa only [v, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply] using
        congrFun (sampledUVSiteFourier_white T y _ (η j)).2
          (torusFirstStepCharacterModeIndex T (η j))
    · exact (sampledUVSiteFourier_black T y _ (η j)).1
  have hw (x : HexCoord) (j : Fin k) : a₁ (v x) j =
      if colour then 0 else torusFirstStepModeGauge y * η j (-(q - (x : HexCoord ⧸ Γ))) := by
    change (torusFirstStepGeneratorColorEquiv k (U (v x))).2 j = _
    rw [hcolour x]
    change ((torusFirstStepGeneratorColorEquiv n
      (torusFirstStepActualGrassmannFourierEquiv T y (v x))).2 (i j).val) = _
    rw [← (torusFirstStepCharacterModeIndex T).apply_symm_apply (i j).val]
    cases colour
    · exact (sampledUVSiteFourier_white T y _ (η j)).1
    · simpa only [v, ↓reduceIte, Pi.zero_apply] using
        congrFun (sampledUVSiteFourier_black T y _ (η j)).2
          (torusFirstStepCharacterModeIndex T (η j))
  have hscale (j : Fin k) (u : HexCoord → ℂ)
      (hu : ∀ x, u x = u 0 * η j (x : HexCoord ⧸ Γ)) :
      u 0 = ∑' x, f x * u x := by
    calc
      _ = u 0 * (∑' x, f x * η j (x : HexCoord ⧸ Γ)) := by rw [hmul, mul_one]
      _ = _ := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro x
        rw [hu x]
        ring
  apply Prod.ext
  · change a₀ (v 0) = a₀ (∑' x, f x • v x)
    rw [a₀.map_tsum hsum]
    simp only [map_smul]
    funext j
    rw [show (∑' x, f x • a₀ (v x)) j = ∑' x, f x * a₀ (v x) j from
      (ContinuousLinearMap.proj j : (Fin k → ℂ) →L[ℂ] ℂ).map_tsum hs₀]
    refine hscale j (fun x => a₀ (v x) j) (fun x => ?_)
    rw [hb, hb]
    cases colour <;> simp [AddChar.map_add_eq_mul, mul_assoc]
  · change a₁ (v 0) = a₁ (∑' x, f x • v x)
    rw [a₁.map_tsum hsum]
    simp only [map_smul]
    funext j
    rw [show (∑' x, f x • a₁ (v x)) j = ∑' x, f x * a₁ (v x) j from
      (ContinuousLinearMap.proj j : (Fin k → ℂ) →L[ℂ] ℂ).map_tsum hs₁]
    refine hscale j (fun x => a₁ (v x) j) (fun x => ?_)
    rw [hw, hw]
    cases colour
    · have hx : -(q - (x : HexCoord ⧸ Γ)) = -q + (x : HexCoord ⧸ Γ) := by abel
      simp only [Bool.false_eq_true, ↓reduceIte, QuotientAddGroup.mk_zero, sub_zero, hx,
        AddChar.map_add_eq_mul, mul_assoc]
    · simp

/-- Convolve each original physical site field with the planar smooth
exterior kernel. The convolution ranges over all lattice lifts of the
site displacements. The two colours use the opposite Fourier signs of
the physical field transformation (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
@[expose] noncomputable def hmsosSampledUVExteriorConvolution {ι : Type*}
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (z : ι)
    (T : RGTorusShape) (y : Fin 3 → ℂ) :
    GeneratorSpace (torusFirstStepSiteCount T) →ₗ[ℂ]
      GeneratorSpace (torusFirstStepSiteCount T) := by
  let n := torusFirstStepSiteCount T
  let Γ := torusFirstStepModePeriodLattice T
  let B := torusFirstStepBlackModeIndex T
  let W := torusFirstStepWhiteModeIndex T
  let f := hmsosSampledUVExteriorLine K z y
  exact (Pi.basisFun ℂ (Fin (2 * n))).constr ℂ fun i =>
    if hi : i.val < n then
      ∑' x : HexCoord, f x • blackVector (B (B.symm ⟨i.val, hi⟩ + (x : HexCoord ⧸ Γ)))
    else
      ∑' x : HexCoord, f x • whiteVector
        (W (W.symm ⟨i.val - n, show i.val - n < n by omega⟩ - (x : HexCoord ⧸ Γ)))

/-- Inserting the planar exterior convolution on every physical leg
leaves the sampled ultraviolet readout unchanged. This equality concerns
the linear maps before taking exterior powers, so it also preserves the
signs and multiplicities of any ordered occurrence word. -/
theorem hmsosSampledUVSiteReadout_comp_exteriorConvolution {ι : Type*}
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (z : ι)
    (cut : TorusFirstStepCutoff)
    (hext : ∀ k, K.externalMultiplier z k =
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k)
    (P : PhysicalDispersionSetup)
    (hplateau : ∀ k, physicalDispersionCutoff P k ≠ 0 → K.externalMultiplier z k = 1)
    (T : RGTorusShape) (y : Fin 3 → ℂ) :
    (hmsosSampledUVSiteReadout T y P).comp (hmsosSampledUVExteriorConvolution K z T y) =
      hmsosSampledUVSiteReadout T y P := by
  let n := torusFirstStepSiteCount T
  let B := torusFirstStepBlackModeIndex T
  let W := torusFirstStepWhiteModeIndex T
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro i
  rw [LinearMap.comp_apply, hmsosSampledUVExteriorConvolution, Module.Basis.constr_basis,
    Pi.basisFun_apply]
  by_cases hi : i.val < n
  · rw [dite_eq_left hi]
    let j : Fin n := ⟨i.val, hi⟩
    have hj : blackVector j = Pi.single i (1 : ℂ) := by
      unfold blackVector
      congr 1
    have h := hmsosSampledUVSiteReadout_eq_exteriorConvolution K z cut hext P hplateau T y
      (B.symm j) true
    simpa only [↓reduceIte, QuotientAddGroup.mk_zero, add_zero, B, Equiv.apply_symm_apply, hj]
      using h.symm
  · rw [dite_eq_right hi]
    let j : Fin n := ⟨i.val - n, by omega⟩
    have hj : whiteVector j = Pi.single i (1 : ℂ) := by
      unfold whiteVector
      congr 1
      apply Fin.ext
      change n + (i.val - n) = i.val
      omega
    have h := hmsosSampledUVSiteReadout_eq_exteriorConvolution K z cut hext P hplateau T y
      (W.symm j) false
    simpa only [Bool.false_eq_true, ↓reduceIte, QuotientAddGroup.mk_zero, sub_zero,
      W, Equiv.apply_symm_apply, hj] using h.symm

/-- The physical connected sourced UV coefficient uses the planar
exterior convolution at every order. The cut and plateau are the
selected chart's matched exterior data. The formula evaluates the
actual twist and source before taking any norm or summing over activity
orders (eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledSourceUVOrder_eq_exteriorConvolution {ι : Type*} {Ξ : Type}
    [TopologicalSpace Ξ] {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (z : ι)
    (cut : TorusFirstStepCutoff)
    (hext : ∀ k, K.externalMultiplier z k =
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k)
    (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (hχ : ∀ i, physicalDispersionCutoff P (hmsosStoppedMomentum T y i) ≤ 1)
    (hplateau : ∀ k, physicalDispersionCutoff P k ≠ 0 → K.externalMultiplier z k = 1)
    (A : RGTorusEdgeOrbit T → ℂ) (r : ℕ) :
    hmsosSampledSourceUVOrder F β ξ T hT w y P A r =
      ExteriorAlgebra.map (hmsosSampledUVSiteReadout T y P)
        (ExteriorAlgebra.map (hmsosSampledUVExteriorConvolution K z T y)
          (hmsosSampledUVSiteOrder F β ξ T hT w y P A r)) := by
  rw [hmsosSampledSourceUVOrder_eq_siteReadout F β ξ T hT w y P hχ,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    hmsosSampledUVSiteReadout_comp_exteriorConvolution K z cut hext P hplateau]

end TiltedIsing.Impl.Transfer

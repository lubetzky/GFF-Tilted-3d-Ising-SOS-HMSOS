-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarWave
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct
import all TiltedIsing.Impl.Transfer.LastModeSourceFormulaBase
import Mathlib.Tactic

/-! # The signed receiving row of an arbitrary lifted planar emitter -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The one-site gauge and Fourier normalization of a lifted emitter.
It is independent of the received flavour and displacement. -/
@[expose] noncomputable def physicalFieldBarePlanarSiteUnit
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (p : HexVertex) : ℂ :=
  let x := torusFirstStepModeCoordinates p.1
  let f := lastModeFourierNormalization T
  let g := torusFirstStepModeGauge G.twist
  let τ := torusFirstStepOrientationCharacter G.twist
  let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  if p.2 then -(f * N⁻¹ * g⁻¹) * (τ x)⁻¹ else -(f⁻¹ * g) * τ x * N

/-- Decompose the smooth lifted emission into the two physical flavour
site rows at its quotient point, retaining the exact lifted phase. -/
theorem physicalFieldBarePlanarSmoothWave_eq_receiving
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (p : HexVertex) :
    let A := movingNativeChart O
    let q : Q[T] := torusFirstStepModeCoordinates p.1
    let μ (i : Fin G.modes) :=
      (adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G A i) : ℂ) *
        (physicalTorusUVJetFactor G S O 0 i)⁻¹
    let label w := if p.2 then jetWhiteLabel w else jetBlackLabel w
    physicalFieldBarePlanarSmoothWave G S O p = physicalFieldBarePlanarSiteUnit G p •
      ∑ w : Fin 2, physicalTorusFieldDiagonalScaling μ
        (physicalT3SiteGenerator G A ((label w, JetMultiIndex.zero), q)) := by
  intro A q μ label
  let C := torusFirstStepGeneratorColorEquiv G.modes
  let x := torusFirstStepModeCoordinates p.1
  let τ := torusFirstStepOrientationCharacter G.twist
  let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have hN : (Fintype.card Q[T] : ℂ) = N := by
    exact congrArg (fun k : ℕ => (k : ℂ))
      (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv).symm
  have hN₀ : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let wave i (z : HexCoord) := Complex.exp (Complex.I *
    (momentumPairing (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) (z.1,z.2) : ℂ))
  have hblack (i : Fin G.modes) : wave i x = τ x * (G.grid i).2 q := by
    simpa only [wave, τ, x, q, AddChar.inv_apply', AddChar.map_neg_eq_inv, inv_inv] using
      torusFirstStep_actualMode_planeWave G.twist (G.grid i).2⁻¹ x
  have hwhite (i : Fin G.modes) : wave i (-x) = (τ x)⁻¹ * ((G.grid i).2 q)⁻¹ := by
    have h := torusFirstStep_actualMode_planeWave G.twist (G.grid i).2⁻¹ (-x)
    change wave i (-x) = τ (-x) * (G.grid i).2⁻¹ (-(QuotientAddGroup.mk' Γ[T] (-x))) at h
    rw [← show (QuotientAddGroup.mk' Γ[T]) x = q from rfl]
    simpa only [map_neg (QuotientAddGroup.mk' Γ[T]), neg_neg, AddChar.map_neg_eq_inv,
      AddChar.inv_apply'] using h
  have hsite :
      (∑ w : Fin 2, physicalTorusFieldDiagonalScaling μ
        (physicalT3SiteGenerator G A ((label w, JetMultiIndex.zero), q))) =
      ∑ i : Fin G.modes, if p.2 then (μ i * ((G.grid i).2 q)⁻¹) • whiteVector i
        else (μ i * (N⁻¹ * (G.grid i).2 q)) • blackVector i := by
    classical
    let a (i : FiniteVolumeBBFGrid Γ[T]) := if p.2 then
      (μ (G.grid.symm i) * (i.2 q)⁻¹) • whiteVector (G.grid.symm i)
      else (μ (G.grid.symm i) * (N⁻¹ * i.2 q)) • blackVector (G.grid.symm i)
    have hr : (∑ i : Fin G.modes, a (G.grid i)) = ∑ i, a i := G.grid.sum_comp a
    have hR : (∑ i : Fin G.modes, a (G.grid i)) =
        ∑ i : Fin G.modes, if p.2 then (μ i * ((G.grid i).2 q)⁻¹) • whiteVector i
          else (μ i * (N⁻¹ * (G.grid i).2 q)) • blackVector i := by
      simp only [a, Equiv.symm_apply_apply]
    rw [← hR, hr, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hb : infraredLabelFlavor (jetBlackLabel w) = w := by fin_cases w <;> rfl
    have hw : infraredLabelFlavor (jetWhiteLabel w) = w := by fin_cases w <;> rfl
    have hb' : (jetBlackLabel w).val % 2 = 0 := by fin_cases w <;> decide
    have hw' : (jetWhiteLabel w).val % 2 ≠ 0 := by fin_cases w <;> decide
    cases hp : p.2 <;>
      simp only [label, hp, Bool.false_eq_true, ite_false, ite_true, physicalT3SiteGenerator,
        finiteVolumeBBFSiteField, jetLegMultiplier_zero, one_mul, finiteVolumeBBFGridField,
        hb, hw, hb', hw', finiteVolumeBBFCharge, AddChar.inv_apply', hN, a, map_sum, map_smul,
        physicalTorusFieldDiagonalScaling_black, physicalTorusFieldDiagonalScaling_white, smul_smul]
    · refine Finset.sum_congr rfl fun χ _ => ?_
      congr 1
      ring
    · refine Finset.sum_congr rfl fun χ _ => ?_
      congr 1
      ring
  rw [hsite]
  apply C.injective
  rw [map_smul, map_sum]
  change C ((torusFirstStepGeneratorColorEquiv G.modes).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  let f := lastModeFourierNormalization T
  let g := torusFirstStepModeGauge G.twist
  have hBlackUnit (hp : p.2 = false) :
      physicalFieldBarePlanarSiteUnit G p = -(f⁻¹ * g) * τ x * N := by
    simp [physicalFieldBarePlanarSiteUnit, hp, f, g, τ, x, N]
  have hWhiteUnit (hp : p.2 = true) :
      physicalFieldBarePlanarSiteUnit G p = -(f * N⁻¹ * g⁻¹) * (τ x)⁻¹ := by
    simp [physicalFieldBarePlanarSiteUnit, hp, f, g, τ, x, N]
  cases hp : p.2
  · apply Prod.ext <;> funext i
    · simp only [hp, Bool.false_eq_true, ite_false, C, Prod.smul_fst, Prod.fst_sum, Finset.sum_apply,
        map_smul, lastMode_colorCoordinates_black, Pi.smul_apply, smul_eq_mul]
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      change μ i * (-(f⁻¹ * g) * wave i x) =
        physicalFieldBarePlanarSiteUnit G p * (μ i * (N⁻¹ * (G.grid i).2 q))
      rw [hblack, hBlackUnit hp]
      symm
      calc
        _ = (μ i * (-(f⁻¹ * g) * (τ x * (G.grid i).2 q))) * (N * N⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hN₀, mul_one]
    · simp [hp, map_smul, C, lastMode_colorCoordinates_black, Prod.snd_sum]
  · apply Prod.ext <;> funext i
    · simp [hp, map_smul, C, lastMode_colorCoordinates_white, Prod.fst_sum]
    · simp only [hp, ite_true, C, Prod.smul_snd, Prod.snd_sum, Finset.sum_apply,
        map_smul, lastMode_colorCoordinates_white, Pi.smul_apply, smul_eq_mul]
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      change μ i * (-(f * N⁻¹ * g⁻¹) * wave i (-x)) =
        physicalFieldBarePlanarSiteUnit G p * (μ i * ((G.grid i).2 q)⁻¹)
      rw [hwhite, hWhiteUnit hp]
      ring

end TiltedIsing.Impl.RG.Packet3

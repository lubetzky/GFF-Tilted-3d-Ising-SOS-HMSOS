-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVExteriorPlateau
import TiltedIsing.Impl.RG.DiracParityFlavorExchange
import Mathlib.Tactic

/-! # Local phases of the actual outer Fourier legs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

private theorem activeModeProjection_color_coord {n : ℕ}
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (v : GeneratorSpace n) :
    let C := torusFirstStepGeneratorColorEquiv n
    (C (finiteVolumeActiveModeProjection S v)).1 i = (C v).1 i ∧
      (C (finiteVolumeActiveModeProjection S v)).2 i = (C v).2 i := by
  intro C
  have hb (j : Fin n) : C (blackVector j) = (Pi.single j 1, 0) := by
    apply Prod.ext <;> funext k
    · simp [C, torusFirstStepGeneratorColorEquiv, blackVector, Pi.single_apply, Fin.ext_iff]
    · simp [C, torusFirstStepGeneratorColorEquiv, blackVector, Pi.single_apply, Fin.ext_iff,
        show n + k.val ≠ j.val by omega]
  have hw (j : Fin n) : C (whiteVector j) = (0, Pi.single j 1) := by
    apply Prod.ext <;> funext k
    · simp [C, torusFirstStepGeneratorColorEquiv, whiteVector, Pi.single_apply, Fin.ext_iff,
        show k.val ≠ n + j.val by omega]
    · simp [C, torusFirstStepGeneratorColorEquiv, whiteVector, Pi.single_apply, Fin.ext_iff]
  let R : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] (ℂ × ℂ) :=
    ((LinearMap.proj i).comp (LinearMap.fst ℂ _ _)).prod
      ((LinearMap.proj i).comp (LinearMap.snd ℂ _ _))
  let Q := R.comp C.toLinearMap
  have he : Q.comp (finiteVolumeActiveModeProjection S) = Q := by
    apply diracGenerator_linear_ext
    · intro j
      change Q (finiteVolumeActiveModeProjection S (blackVector j)) = Q (blackVector j)
      rw [finiteVolumeActiveModeProjection_black]
      split_ifs with h
      · rfl
      · have hj : i ≠ j := fun hEq => h (hEq ▸ hi)
        rw [map_zero]
        simp [Q, R, hb, Pi.single_apply, hj]
        rfl
    · intro j
      change Q (finiteVolumeActiveModeProjection S (whiteVector j)) = Q (whiteVector j)
      rw [finiteVolumeActiveModeProjection_white]
      split_ifs with h
      · rfl
      · have hj : i ≠ j := fun hEq => h (hEq ▸ hi)
        rw [map_zero]
        simp [Q, R, hw, Pi.single_apply, hj]
        rfl
  have hv := LinearMap.congr_fun he v
  exact ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩

/-- A retained outer Fourier leg is a planar wave at any compatible
lift, with one site gauge and the original field normalization. The
waves are taken at the original shifted reciprocal momentum. The
ordinary external line is evaluated on its plateau, and the carrier
is the actual reflected, dual and projected outer carrier.
See the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalTorusOuterSiteMap_retained_eq_liftedWaves
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (i : Fin G.modes)
    (hi : i ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid))
    (hslow : 0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (b w : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) (xb xw : HexCoord)
    (hb : (xb : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T b)
    (hw : (xw : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T w) :
    let C := torusFirstStepGeneratorColorEquiv G.modes
    let L := physicalTorusOuterSiteMap G O cut r G.sites
    let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let R := torusFirstStepModeCoordinates
    let k := torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹
    let wave (x : HexCoord) :=
      Complex.exp (Complex.I * (momentumPairing k (x.1, x.2) : ℂ))
    (C (L (blackVector b))).1 i =
      -(f⁻¹ * torusFirstStepModeGauge G.twist) *
        torusFirstTreesWhiteSiteGauge G.twist xb * wave (R xb) ∧
    (C (L (whiteVector w))).2 i =
      -(f * N⁻¹ * (torusFirstStepModeGauge G.twist)⁻¹) *
        torusFirstTreesBlackSiteGauge G.twist xw * wave (-(R xw)) := by
  intro C L N f R k wave
  let φ := lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
    (r * Real.sqrt cut.cutoff.d.val) G.sites G.grid (movingNativeChart O).shell.p
  let M := (firstBulkDualGeneratorMap G.modes).comp φ
  let Q := physicalTorusUVSiteLift cut G.twist r G.sites
  let η := (G.grid i).2
  let τ := torusFirstStepOrientationCharacter G.twist
  let Γ := torusFirstStepModePeriodLattice T
  let m := torusFirstStepModeQuotientEquiv T
  have hb' : (R xb : HexCoord ⧸ Γ) = m (rgBerezinCoordinateIndex T b) :=
    (torusFirstStepModeQuotientEquiv_mk T xb).symm.trans (congrArg m hb)
  have hw' : (R xw : HexCoord ⧸ Γ) = m (rgBerezinCoordinateIndex T w) :=
    (torusFirstStepModeQuotientEquiv_mk T xw).symm.trans (congrArg m hw)
  have hbwave : wave (R xb) = τ (R xb) * η (R xb : HexCoord ⧸ Γ) := by
    simpa only [wave, k, η, τ, AddChar.inv_apply', AddChar.map_neg_eq_inv, inv_inv] using
      torusFirstStep_actualMode_planeWave G.twist η⁻¹ (R xb)
  have hwwave : wave (-(R xw)) = (τ (R xw))⁻¹ * η (-(R xw : HexCoord ⧸ Γ)) := by
    have hw := torusFirstStep_actualMode_planeWave G.twist η⁻¹ (-(R xw))
    change wave (-(R xw)) = τ (-(R xw)) * (η⁻¹) (-(QuotientAddGroup.mk' Γ (-(R xw)))) at hw
    rw [map_neg (QuotientAddGroup.mk' Γ), neg_neg, AddChar.inv_apply', AddChar.map_neg_eq_inv] at hw
    rw [AddChar.map_neg_eq_inv]
    exact hw
  have h := physicalTorusUVDualGrid_site G cut r hr (movingNativeChart O).shell.p hsep i hslow b w
  have hB := (activeModeProjection_color_coord _ i hi (M (Q (blackVector b)))).1
  have hW := (activeModeProjection_color_coord _ i hi (M (Q (whiteVector w)))).2
  change (C (L (blackVector b))).1 i = (C (M (Q (blackVector b)))).1 i at hB
  change (C (L (whiteVector w))).2 i = (C (M (Q (whiteVector w)))).2 i at hW
  change (C (M (Q (blackVector b)))).1 i =
      -(f⁻¹ * torusFirstStepModeGauge G.twist) * η (m (rgBerezinCoordinateIndex T b)) ∧
    (C (M (Q (whiteVector w)))).2 i =
      -(f * N⁻¹) * η (-(m (rgBerezinCoordinateIndex T w))) at h
  constructor
  · rw [hB, h.1, hbwave, ← hb']
    have hτ := (τ.val_isUnit (R xb)).ne_zero
    change _ = -(f⁻¹ * torusFirstStepModeGauge G.twist) * (τ (R xb))⁻¹ *
      (τ (R xb) * η (R xb : HexCoord ⧸ Γ))
    calc
      _ = (-(f⁻¹ * torusFirstStepModeGauge G.twist) * η (R xb : HexCoord ⧸ Γ)) *
          ((τ (R xb))⁻¹ * τ (R xb)) := by rw [inv_mul_cancel₀ hτ, mul_one]
      _ = _ := by ring
  · rw [hW, h.2, hwwave, ← hw']
    have hτ := (τ.val_isUnit (R xw)).ne_zero
    have hPhase : torusFirstStepModeGauge G.twist ≠ 0 := Complex.exp_ne_zero _
    change _ = -(f * N⁻¹ * (torusFirstStepModeGauge G.twist)⁻¹) *
      (torusFirstStepModeGauge G.twist * τ (R xw)) *
      ((τ (R xw))⁻¹ * η (-(R xw : HexCoord ⧸ Γ)))
    calc
      _ = (-(f * N⁻¹) * η (-(R xw : HexCoord ⧸ Γ))) *
          (((torusFirstStepModeGauge G.twist)⁻¹ * torusFirstStepModeGauge G.twist) *
            (τ (R xw) * (τ (R xw))⁻¹)) := by
        rw [inv_mul_cancel₀ hPhase, mul_inv_cancel₀ hτ, one_mul, mul_one]
      _ = _ := by ring

/-- On the selected chart the original exterior cutoff is identically
one at every retained outer mode. This supplies the plateau premise
of the lifted Fourier leg identity on the full outgoing carrier. -/
theorem physicalTorusOuterModeCutoff_eq_one_of_retained
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d) (hangle : d ≤ liquidRootAngle₁ w / 4)
    (Fchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (i : Fin G.modes)
    (hi : i ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid)) :
    torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹ = 1 := by
  have hχne := (Finset.mem_filter.mp hi).2
  have houter := physicalTorusUVOuterCutoff_eq_physical_of_ne_zero G S O hO.2.1
    (physicalTorusUVOuterCutoff_eq_of_physicalChart S.family S.member O hO) i hχne
  unfold torusFirstStepActualModeCutoff
  rw [hcut]
  exact physicalTorusUVStaticCutoff_eq_one_of_movingSupport w d hd hangle hinside
    S.family Fchart hscale S.member _ (torusFirstStepActualModeMomentum_mem _ _)
    (houter.trans_ne hχne)

/-- The two signed normalization factors of the lifted outer waves
multiply to one inverse volume. The local input gauges are accounted
for separately by the gauge of the complete paired endpoint. -/
theorem physicalTorusOuterFourier_pair_normalization (T : RGTorusShape) (y : Fin 3 → ℂ) :
    let f := lastModeFourierNormalization T
    let g := torusFirstStepModeGauge y
    let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    (-(f⁻¹ * g)) * (-(f * N⁻¹ * g⁻¹)) = N⁻¹ := by
  intro f g N
  have hf : f ≠ 0 := by
    unfold f lastModeFourierNormalization
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)).ne'
  have hg : g ≠ 0 := Complex.exp_ne_zero _
  calc
    _ = ((f⁻¹ * f) * (g * g⁻¹)) * N⁻¹ := by ring
    _ = _ := by rw [inv_mul_cancel₀ hf, mul_inv_cancel₀ hg, one_mul, one_mul]

end TiltedIsing.Impl.RG.Packet3


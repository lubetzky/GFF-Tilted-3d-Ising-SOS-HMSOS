-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterFourierPhase
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterFourierPhase
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct
import all TiltedIsing.Impl.Transfer.LastModeSourceFormulaBase

/-! # Absorbed waves on the actual retained Fourier coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

private theorem colourCoords_maskedDiagonal {n : ℕ}
    (S T : Finset (Fin n)) (z : Fin n → ℂ) (v : GeneratorSpace n) :
    let C := torusFirstStepGeneratorColorEquiv n
    let P := (finiteVolumeActiveModeProjection T).comp
      ((physicalTorusFieldDiagonalScaling z).comp (finiteVolumeActiveModeProjection S))
    C (P v) =
      (fun i => (if i ∈ S ∧ i ∈ T then z i else 0) * (C v).1 i,
       fun i => (if i ∈ S ∧ i ∈ T then z i else 0) * (C v).2 i) := by
  intro C P
  let a (i : Fin n) := if i ∈ S ∧ i ∈ T then z i else 0
  let Q := (C.toLinearMap.comp P)
  let A : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)) :=
    ((LinearMap.pi fun i => a i • ((LinearMap.proj i).comp (LinearMap.fst ℂ _ _)))).prod
      (LinearMap.pi fun i => a i • ((LinearMap.proj i).comp (LinearMap.snd ℂ _ _)))
  have hb (i : Fin n) : Q (blackVector i) = A (C (blackVector i)) := by
    have hi : P (blackVector i) = a i • blackVector i := by
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
        simp [P, a, hs, ht, physicalTorusFieldDiagonalScaling_black]
    change C (P (blackVector i)) = _
    rw [hi, map_smul, show C (blackVector i) = (Pi.single i 1, 0)
      from lastMode_colorCoordinates_black i]
    apply Prod.ext <;> funext j
    · change a i * (Pi.single i (1 : ℂ) : Fin n → ℂ) j = a j * (Pi.single i (1 : ℂ) : Fin n → ℂ) j
      by_cases h : j = i <;> simp [Pi.single_apply, h]
    · change a i * 0 = a j * 0
      simp
  have hw (i : Fin n) : Q (whiteVector i) = A (C (whiteVector i)) := by
    have hi : P (whiteVector i) = a i • whiteVector i := by
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
        simp [P, a, hs, ht, physicalTorusFieldDiagonalScaling_white]
    change C (P (whiteVector i)) = _
    rw [hi, map_smul, show C (whiteVector i) = (0, Pi.single i 1)
      from lastMode_colorCoordinates_white i]
    apply Prod.ext <;> funext j
    · change a i * 0 = a j * 0
      simp
    · change a i * (Pi.single i (1 : ℂ) : Fin n → ℂ) j = a j * (Pi.single i (1 : ℂ) : Fin n → ℂ) j
      by_cases h : j = i <;> simp [Pi.single_apply, h]
  have he : Q = A.comp C.toLinearMap := by
    apply (Pi.basisFun ℂ (Fin (2*n))).ext
    intro j
    rw [Pi.basisFun_apply]
    change Q (Pi.single j 1) = A (C (Pi.single j 1))
    by_cases hj : j.val < n
    · exact hb ⟨j.val, hj⟩
    · let i : Fin n := ⟨j.val - n, by omega⟩
      have hi : (⟨n + i.val, by omega⟩ : Fin (2*n)) = j := by
        apply Fin.ext
        change n + (j.val - n) = j.val
        omega
      simpa only [whiteVector, hi] using hw i
  exact LinearMap.congr_fun he v

/-- The retained coefficient is the inverse absorbed jet factor on
the intersection of the two actual mode masks. The coefficient is zero
off that intersection. The two signs and the Fourier normalization
come from the original site pullback. -/
theorem physicalTorusUVRetainedSiteMap_waves_of_plateau
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0) (j : Fin 2)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (i : Fin G.modes)
    (hslow : 0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (b w : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let Γ := torusFirstStepModePeriodLattice T
    let A := physicalNativeShellChart (movingNativeChart O)
    let q (D : AdaptedInfraredCutoffData) := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) ∘ G.grid
    let keep := i ∈ coefficientRgRetainedCutoffModes O 0 (q O) ∧
      i ∈ coefficientRgRetainedCutoffModes A (if j = 0 then 0 else 1) (q A)
    let scale := if keep then (physicalTorusUVJetFactor G S O j i)⁻¹ else 0
    let C := torusFirstStepGeneratorColorEquiv G.modes
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites j
    let x := torusFirstStepModeQuotientEquiv T ∘ rgBerezinCoordinateIndex T
    let f := lastModeFourierNormalization T
    let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    (C (L (blackVector b))).1 i = scale * (-(f⁻¹ * torusFirstStepModeGauge G.twist) * (G.grid i).2 (x b)) ∧
    (C (L (whiteVector w))).2 i = scale * (-(f * N⁻¹) * (G.grid i).2 (-(x w))) := by
  intro Γ A q keep scale C L x f N
  let F := (firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) G.sites G.grid (movingNativeChart O).shell.p)
  let lift := physicalTorusUVSiteLift cut G.twist r G.sites
  let J₀ := coefficientRgRetainedCutoffModes O 0 (q O)
  let J₁ := coefficientRgRetainedCutoffModes A (if j = 0 then 0 else 1) (q A)
  let z (v : Fin G.modes) := (physicalTorusUVJetFactor G S O j v)⁻¹
  have hm (v : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
      C (L v) =
        (fun k => (if k ∈ J₀ ∧ k ∈ J₁ then z k else 0) * (C (F (lift v))).1 k,
         fun k => (if k ∈ J₀ ∧ k ∈ J₁ then z k else 0) * (C (F (lift v))).2 k) :=
    colourCoords_maskedDiagonal J₀ J₁ z (F (lift v))
  obtain ⟨hb, hw⟩ := physicalTorusUVDualGrid_site G cut r hr
    (movingNativeChart O).shell.p hsep i hslow b w
  refine ⟨?_, ?_⟩
  · exact (congrArg (fun a => a.1 i) (hm (blackVector b))).trans (congrArg (scale * ·) hb)
  · exact (congrArg (fun a => a.2 i) (hm (whiteVector w))).trans (congrArg (scale * ·) hw)

/-- A surviving absorbed leg on any compatible plane lift is the
physical shifted wave with its local site gauge and one absorbed
reciprocal factor. Both retained-mode masks appear in the statement. -/
theorem physicalTorusUVRetainedSiteMap_eq_liftedWaves_of_retained
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0) (j : Fin 2)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (i : Fin G.modes)
    (hslow : 0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (b w : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) (xb xw : HexCoord)
    (hb : (xb : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T b)
    (hw : (xw : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T w) :
    let Γ := torusFirstStepModePeriodLattice T
    let A := physicalNativeShellChart (movingNativeChart O)
    let q (D : AdaptedInfraredCutoffData) := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) ∘ G.grid
    i ∈ coefficientRgRetainedCutoffModes O 0 (q O) →
    i ∈ coefficientRgRetainedCutoffModes A (if j = 0 then 0 else 1) (q A) →
    let C := torusFirstStepGeneratorColorEquiv G.modes
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites j
    let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let R := torusFirstStepModeCoordinates
    let k := torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹
    let wave (x : HexCoord) := Complex.exp (Complex.I * (momentumPairing k (x.1, x.2) : ℂ))
    let z := (physicalTorusUVJetFactor G S O j i)⁻¹
    (C (L (blackVector b))).1 i = z * (-(f⁻¹ * torusFirstStepModeGauge G.twist) *
      torusFirstTreesWhiteSiteGauge G.twist xb * wave (R xb)) ∧
    (C (L (whiteVector w))).2 i = z * (-(f * N⁻¹ * (torusFirstStepModeGauge G.twist)⁻¹) *
      torusFirstTreesBlackSiteGauge G.twist xw * wave (-(R xw))) := by
  intro Γ A q hi ho C L N f R k wave z
  let F := (firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) G.sites G.grid (movingNativeChart O).shell.p)
  let lift := physicalTorusUVSiteLift cut G.twist r G.sites
  let J₀ := coefficientRgRetainedCutoffModes O 0 (q O)
  let J₁ := coefficientRgRetainedCutoffModes A (if j = 0 then 0 else 1) (q A)
  let d (v : Fin G.modes) := (physicalTorusUVJetFactor G S O j v)⁻¹
  let L₀ := physicalTorusOuterSiteMap G O cut r G.sites
  obtain ⟨hblack,hwhite⟩ :=
    physicalTorusOuterSiteMap_retained_eq_liftedWaves G O cut r hr hsep i hi hslow b w xb xw hb hw
  have hoBlack : (C (L₀ (blackVector b))).1 i = (C (F (lift (blackVector b)))).1 i :=
    (activeModeProjection_color_coord J₀ i hi (F (lift (blackVector b)))).1
  have hoWhite : (C (L₀ (whiteVector w))).2 i = (C (F (lift (whiteVector w)))).2 i :=
    (activeModeProjection_color_coord J₀ i hi (F (lift (whiteVector w)))).2
  have him : i ∈ J₀ ∧ i ∈ J₁ := ⟨hi, ho⟩
  constructor
  · have hBlack := congrArg (fun v => v.1 i)
      (colourCoords_maskedDiagonal J₀ J₁ d (F (lift (blackVector b))))
    change (C (L (blackVector b))).1 i = (if i ∈ J₀ ∧ i ∈ J₁ then z else 0) *
      (C (F (lift (blackVector b)))).1 i at hBlack
    rw [hBlack, if_pos him, ← hoBlack, hblack]
  · have hWhite := congrArg (fun v => v.2 i)
      (colourCoords_maskedDiagonal J₀ J₁ d (F (lift (whiteVector w))))
    change (C (L (whiteVector w))).2 i = (if i ∈ J₀ ∧ i ∈ J₁ then z else 0) *
      (C (F (lift (whiteVector w)))).2 i at hWhite
    rw [hWhite, if_pos him, ← hoWhite, hwhite]

/-- The absorptive reciprocal costs at most two on each emitted leg
under the same per-mode reserve used for the native vacuum. -/
theorem physicalTorusUVJetFactor_inv_norm_le_of_reserve
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (i : Fin G.modes) (h : ‖physicalTorusUVJetFactor G S O j i - 1‖ ≤ 1/2) :
    ‖(physicalTorusUVJetFactor G S O j i)⁻¹‖ ≤ 2 := by
  let d := physicalTorusUVJetFactor G S O j i
  have hd : 1 / 2 ≤ ‖d‖ := by
    have hb : ‖(1 : ℂ)‖ ≤ ‖d‖ + ‖1 - d‖ := by
      simpa only [add_sub_cancel] using norm_add_le d (1-d)
    rw [norm_one, norm_sub_rev] at hb
    linarith
  rw [norm_inv]
  calc
    _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hd
    _ = _ := by norm_num

end TiltedIsing.Impl.RG.Packet3


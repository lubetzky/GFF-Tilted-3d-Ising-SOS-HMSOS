-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingFullGridLog
import all TiltedIsing.Impl.Transfer.LastModeMovingInitialGrid
import all TiltedIsing.Impl.Transfer.LastModeMovingVacuum
import all TiltedIsing.Impl.Transfer.LastModeMovingFullGridLog
import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedMoment
import TiltedIsing.Impl.Transfer.LastModeMovingDeletedFactor
import TiltedIsing.Impl.Transfer.LastModeStoppedQuadratic
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.Tactic

/-! # The actual stopped polynomial as the outer shifted-grid partial moment -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Lozenge Dimers
open scoped FirstSourceGaussianBanach

private theorem lastMode_jointSplit_eq_gridRestrictions (m k : ℕ) :
    firstStepJointGeneratorSplit m k =
      (lastModeGridRestriction (Fin.castAdd k : Fin m → Fin (m + k))).prod
        (lastModeGridRestriction (Fin.natAdd m : Fin k → Fin (m + k))) := by
  let b : Fin m ↪ Fin (m + k) := ⟨Fin.castAdd k, Fin.castAdd_injective m k⟩
  let s : Fin k ↪ Fin (m + k) := ⟨Fin.natAdd m, Fin.natAdd_injective k m⟩
  have hproj {d : ℕ} (e : Fin d ↪ Fin (m + k)) (v : GeneratorSpace (m + k)) :
      firstStepRetainedGeneratorProjection e v = lastModeGridRestriction e v := by
    apply (torusFirstStepGeneratorColorEquiv d).injective
    rw [lastModeGridRestriction_colourCoords e]
    simp only [firstStepRetainedGeneratorProjection, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  apply LinearMap.ext
  intro v
  have h := firstStepJointGeneratorSplit_colourReindex id b s (fun _ => rfl) (fun _ => rfl) v
  dsimp only at h
  rw [Function.comp_id, Function.comp_id, LinearEquiv.symm_apply_apply, hproj, hproj] at h
  exact h

private theorem lastMode_matched_localSymbol
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ν : Fin 2) (k : ℝ × ℝ) :
    physicalDressedDispersion M.physical k =
      localDispersion M.infrared.shell ν (physicalTorusChartDifference k (M.infrared.shell.p ν)) := by
  obtain ⟨m, n, hp⟩ := physicalTorusChartDifference_reconstruct_shell k (M.infrared.shell.p ν)
  unfold localDispersion
  rw [M.infrared_symbol_eq]
  conv_lhs => rw [hp, physicalDressedDispersion_periodic]

private theorem lastMode_matched_outerCutoff_of_positive
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hP : sourceFastSetup F z = M.physical) (hχ : M.infrared.shell.chi = M.physical.chi)
    (k : ℝ × ℝ) (ν : Fin 2)
    (hν : 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference k (M.infrared.shell.p ν))) :
    physicalDispersionCutoff M.physical k =
      adaptedInfraredCutoff M.infrared 0 (physicalTorusChartDifference k (M.infrared.shell.p ν)) := by
  let A (i : Fin 2) := physicalDispersionAdaptedCutoff M.physical
    (physicalTorusChartDifference k (physicalDispersionPointCoordinates M.physical i))
  have hA (i : Fin 2) : adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference k (M.infrared.shell.p i)) = A i := by
    rw [M.outerCutoff_eq_physical_of_profile hχ]
    have hp : M.infrared.shell.p i = physicalDispersionPointCoordinates M.physical i := by
      fin_cases i
      · exact M.center_eq.1.trans M.plus_eq
      · exact M.center_eq.2.trans M.minus_eq
    rw [hp]
  rw [hA ν] at hν ⊢
  have h := witnessMovingCutoff_chartDisjoint F z k
  rw [hP] at h
  change A 0 = 0 ∨ A 1 = 0 at h
  change A 0 + A 1 = A ν
  fin_cases ν
  · rw [h.resolve_left hν.ne', add_zero]
    rfl
  · rw [h.resolve_right hν.ne', zero_add]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transport the stopped polynomial of any compensated grid input on
the actual slow carrier, with both selected modes external to the
Gaussian inverse. The scalar from the ultraviolet chart is common to
the marked and unmarked polynomials (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem LastModeMovingCoordinates.stoppedPolynomial_eq_outerGridMoment_of_inputReadout
    {T : RGTorusShape} {y : Fin 3 → ℂ}
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (S : LastModeMovingCoordinates T y)
    {d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (ω : Fin S.discarded → Fin 2)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (hp : ∀ ν, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ν)).val = 1)
    (hscale : S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J)
    (U : WitnessMovingRetainedAlgebra T y S.family S.member) (X : Algebra d) (C₀ : ℂ) :
    let P := sourceFastSetup S.family S.member
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      Dk (S.mode 0) (S.mode 1)
    ΔD ≠ 0 →
    let h := (Fintype.card_congr S.order.symm).trans (Fintype.card_fin (S.discarded + 2))
    let perm := (finCongr h.symm).trans ((Fintype.equivFin _).symm.trans S.order.symm)
    let transform := lastModeMovingFieldChange T perm S.scale S.scale_ne
    let E := (S.terminalGridEmbedding ω (Function.Embedding.refl _)).trans grid.symm.toEmbedding
    let jet j := witnessMovingCompensatingJet P (S.momentum j)
    ExteriorAlgebra.map transform.toLinearMap
      (lastModeCarrierCast h (U * bilinearExp _ (movingSlowJetKernel jet))) =
        Complex.exp C₀ • ExteriorAlgebra.map (S.scale • lastModeGridRestriction E) X →
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let b i := localDispersion M.infrared.shell (grid i).1 (q i)
    let g i := if i ∈ Finset.univ.image e then
      (adaptedInfraredCutoff M.infrared 0 (q i) : ℂ) / b i else 0
    let K₀ := bilinearForm d (Matrix.diagonal b)
    let selected := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
      Fin.natAdd S.discarded
    let ψ := S.scale • lastModeGridRestriction selected
    lastModeMovingStoppedPolynomial T y S.family S.member h transform U =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
          (M.torusHistory.Z S.J / (T.scale : ℂ)) ^ 2 * ΔD) •
        (Complex.exp C₀ • (finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ X *
          IsNilpotent.exp (ExteriorAlgebra.map ψ K₀))) := by
  classical
  intro P ΔD hΔ h perm transform E jet hY Γ τ e q b g K₀ selected ψ
  let m := S.discarded
  let χ := witnessMovingModeCutoff T y P
  let p i := torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm i)
  let f i := physicalDressedDispersion P (p i) / (χ i : ℂ)
  let sel ν := (S.order (Fin.natAdd m ν)).val
  have hP' : P = M.physical := hP
  have hsymbol : rgDressedFourierDispersion P = Dk :=
    (congrArg rgDressedFourierDispersion hP).trans M.symbol_eq.symm
  have hmode (ν : Fin 2) : S.mode ν = rgFourierProjection (p (sel ν)) := by
    simp only [LastModeMovingCoordinates.mode, LastModeMovingCoordinates.momentum,
      Equiv.symm_apply_apply]
    rfl
  have hΔ' : deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgDressedFourierDispersion P) (rgFourierProjection (p (sel 0))) (rgFourierProjection (p (sel 1))) ≠ 0 := by
    rw [hsymbol, ← hmode 0, ← hmode 1]
    exact hΔ
  have hf := lastMode_movingFreeFactor_eq_deletedDeterminant_of_plateau T y
    S.family S.member (sel 0) (sel 1) (hp 0) (hp 1)
  change firstStepConvolutionNormalization (P.mu ∘ p) χ *
    (∏ j ∈ Finset.univ.filter (fun j => 0 < χ j) \ {sel 0, sel 1}, f j) = _ at hf
  rw [← lastMode_moving_prod_discarded χ S.order f] at hf
  have hprod := right_ne_zero_of_mul (hf.symm ▸ hΔ')
  have hc₀ (i : Fin m) : f (S.order (Fin.castAdd 2 i)).val ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  have hidx (i : Fin m) : E (Fin.castAdd 2 i) = e i := by
    change grid.symm (S.terminalGridEmbedding ω (Function.Embedding.refl _) (Fin.castAdd 2 i)) = _
    rw [S.terminalGridEmbedding_castAdd]
    rfl
  have hG (i : Fin m) : g (E (Fin.castAdd 2 i)) = (f (S.order (Fin.castAdd 2 i)).val)⁻¹ := by
    rw [hidx]
    have hi : e i ∈ Finset.univ.image e := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have heq : grid (e i) = S.discardedGridEmbedding ω i := grid.apply_symm_apply _
    let x := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
    have hq : q (e i) = x := by
      dsimp only [q]
      rw [heq, S.discardedGridEmbedding_momentum]
    have hb : b (e i) = physicalDressedDispersion P (S.discardedMomentum i) := by
      dsimp only [b]
      rw [hq, heq, hP']
      exact (lastMode_matched_localSymbol M (ω i) (S.discardedMomentum i)).symm
    have hcut : χ (S.order (Fin.castAdd 2 i)).val = adaptedInfraredCutoff M.infrared 0 x := by
      change physicalDispersionCutoff P (S.discardedMomentum i) = _
      rw [hP']
      exact lastMode_matched_outerCutoff_of_positive M S.family S.member hP hχ _ _ (hActive i)
    dsimp only [g]
    rw [ite_eq_left hi, hq, hb]
    change _ = (physicalDressedDispersion P (S.discardedMomentum i) /
      (χ (S.order (Fin.castAdd 2 i)).val : ℂ))⁻¹
    rw [hcut, inv_div]
  let v (i : Fin m) := S.scale ^ 2 * f (S.order (Fin.castAdd 2 i)).val
  have hv : IsUnit v := (Pi.isUnit_iff).mpr fun i =>
    (isUnit_iff_ne_zero).mpr (mul_ne_zero (pow_ne_zero _ S.scale_ne) (hc₀ i))
  have hdiag : (Matrix.diagonal v)⁻¹.transpose = Matrix.diagonal (fun i => (v i)⁻¹) := by
    rw [Matrix.inv_diagonal, Matrix.diagonal_transpose]
    congr 1
    funext i
    calc
      Ring.inverse v i = ((hv.unit⁻¹ : (Fin m → ℂ)ˣ) : Fin m → ℂ) i :=
        congrFun (Ring.inverse_unit hv.unit) i
      _ = (↑((hv.apply i).unit⁻¹) : ℂ) := hv.val_inv_apply i
      _ = _ := by simp
  have hg : ∀ j, j ∉ Set.range (E ∘ Fin.castAdd 2) → g j = 0 := by
    intro j hj
    apply ite_eq_right
    intro hi
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
    exact hj ⟨i, hidx i⟩
  have hcov (i : Fin m) : S.scale ^ 2 * (v i)⁻¹ = g (E (Fin.castAdd 2 i)) := by
    rw [hG]
    dsimp only [v]
    rw [mul_inv_rev, ← mul_assoc]
    field_simp [S.scale_ne]
  have hfields (ν : Fin 2) : b (selected ν) = physicalDressedDispersion P (p (sel ν)) := by
    have heq : grid (selected ν) = (ν, ((torusFirstStepCharacterModeIndex T).symm (sel ν))⁻¹) := by
      change grid (grid.symm _) = _
      rw [grid.apply_symm_apply, Function.comp_apply, S.terminalGridEmbedding_natAdd]
    have hq : q (selected ν) = physicalTorusChartDifference (p (sel ν)) (M.infrared.shell.p ν) := by
      rw [show q (selected ν) = finiteVolumeBBFGridMomentum Γ τ (grid (selected ν)) from rfl, heq]
      have h := LastModeMovingCoordinates.selectedGridMomentum_eq
        { S with q := fun i => physicalTorusChartDifference (S.momentum
            (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded i)))) (M.infrared.shell.p i) }
        M.infrared.shell.p ν rfl
      simpa only [LastModeMovingCoordinates.momentum, Equiv.symm_apply_apply] using h
    dsimp only [b]
    rw [hq, heq, hP']
    exact (lastMode_matched_localSymbol M ν (p (sel ν))).symm
  let selEmb : Fin 2 ↪ Fin d := ⟨selected,
    grid.symm.injective.comp ((S.terminalGridEmbedding ω (Function.Embedding.refl _)).injective.comp
      (Fin.natAdd_injective 2 m))⟩
  have hkin : ExteriorAlgebra.map ψ K₀ =
      bilinearForm 2 (Matrix.diagonal fun ν => S.scale ^ 2 * physicalDressedDispersion P (p (sel ν))) := by
    change ExteriorAlgebra.map (S.scale • lastModeGridRestriction selEmb)
      (bilinearForm d (Matrix.diagonal b)) = _
    rw [lastMode_scaledGridRestriction_diagonal]
    congr 2
    funext ν
    exact congrArg (fun z : ℂ => S.scale ^ 2 * z) (hfields ν)
  have hRead := lastModeMovingStoppedPolynomial_eq_deletedMoment_of_plateau T y
    S.family S.member S.order S.scale (M.torusHistory.Z S.J) S.scale_ne hscale
    U (hp 0) (hp 1) hΔ'
  dsimp only at hRead
  rw [hsymbol, ← hmode 0, ← hmode 1] at hRead
  let Y := ExteriorAlgebra.map transform.toLinearMap
    (lastModeCarrierCast h (U * bilinearExp _ (movingSlowJetKernel jet)))
  let J := firstStepJointGeneratorSplit m 2
  let fac := (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
    (M.torusHistory.Z S.J / (T.scale : ℂ)) ^ 2 * ΔD
  let K := Matrix.diagonal fun ν => S.scale ^ 2 * physicalDressedDispersion P (p (sel ν))
  change lastModeMovingStoppedPolynomial T y S.family S.member h transform U =
    fac • (finiteVolumeShellMoment (Matrix.diagonal v)⁻¹.transpose
      ((LinearMap.fst ℂ _ _).comp J) ((LinearMap.snd ℂ _ _).comp J) Y * bilinearExp 2 K) at hRead
  rw [hRead, hdiag, show Y = _ from hY, show J =
      (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2))).prod
        (lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2))) from
    lastMode_jointSplit_eq_gridRestrictions m 2]
  have hK : bilinearExp 2 K = IsNilpotent.exp (ExteriorAlgebra.map ψ K₀) := by
    rw [hkin, bipartiteBilinearExp_eq_nilpotent_exp]
  rw [hK]
  have hscaled :
      diracScalarGeneratorMap S.scale (id : Fin (m + 2) → _) id = S.scale • LinearMap.id := by
    apply (Pi.basisFun ℂ (Fin (2 * (m + 2)))).ext
    intro j
    obtain ⟨i | i, rfl⟩ := (colorSumEquiv (m + 2)).surjective j
    · rw [Pi.basisFun_apply, colorSumEquiv_inl]
      change S.scale • gaussianGeneratorMap id id (blackVector i) = S.scale • blackVector i
      rw [gaussianGeneratorMap_black, id_eq]
    · rw [Pi.basisFun_apply, colorSumEquiv_inr]
      change S.scale • gaussianGeneratorMap id id (whiteVector i) = S.scale • whiteVector i
      rw [gaussianGeneratorMap_white, id_eq]
  have hmoment := lastMode_terminalSelectedMoment_rescale E g hg S.scale (fun i => (v i)⁻¹) hcov X
  rw [hscaled, LinearMap.smul_comp, LinearMap.id_comp] at hmoment
  simp only [LinearMap.fst_prod, LinearMap.snd_prod, finiteVolumeShellMoment, map_smul,
    smul_mul_assoc] at hmoment ⊢
  have hψ : S.scale • lastModeGridRestriction (E ∘ Fin.natAdd m) = ψ := rfl
  rw [← hmoment, hψ]

set_option backward.isDefEq.respectTransparency false in
/-- Put the actual zero-source stopped polynomial on the full shifted grid.
The only Gaussian inverse comes from the discarded modes. The selected
exponential and the ultraviolet scalar are both retained, so this identity
can be used before or after taking the final Berezin integral
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.polynomial_atZero_eq_outerGridMoment_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ}
    {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) (S : LastModeMovingCoordinates T y)
    (F : Finset FirstSourceEdge)
    (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0) {n d : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (ω : Fin S.discarded → Fin 2)
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (hp : ∀ ν, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ν)).val = 1)
    (hscale : S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J) :
    let P := sourceFastSetup S.family S.member
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      Dk (S.mode 0) (S.mode 1)
    ΔD ≠ 0 →
    let V := witnessSpatialInteraction D β ξ hT cut y c out
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional C) V
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U
      (firstSourceOrdinaryLogCoefficient moment j)‖)) →
    let W := ∑' j, firstSourceOrdinaryLogCoefficient moment j
    let C₀ := grassmannScalarPart n W
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid M.infrared.shell.p
    let a (i : Fin d) :=
      witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let X := NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
      bilinearForm d (Matrix.diagonal a))
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let b i := localDispersion M.infrared.shell (grid i).1 (q i)
    let g i := if i ∈ Finset.univ.image e then
      (adaptedInfraredCutoff M.infrared 0 (q i) : ℂ) / b i else 0
    let K₀ := bilinearForm d (Matrix.diagonal b)
    let selected := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
      Fin.natAdd S.discarded
    let ψ := S.scale • lastModeGridRestriction selected
    S.polynomial D β ξ hT cut.cutoff.weights F 0 =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
          (M.torusHistory.Z S.J / (T.scale : ℂ)) ^ 2 * ΔD) •
        (Complex.exp C₀ • (finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ X *
          IsNilpotent.exp (ExteriorAlgebra.map ψ K₀))) := by
  intro P ΔD hΔ V C moment hsum W C₀ φ a X Γ τ e q b g K₀ selected ψ
  exact S.stoppedPolynomial_eq_outerGridMoment_of_inputReadout M grid ω hP hχ hActive hp hscale
    (S.firstPolynomial D β ξ hT cut.cutoff.weights F 0) X C₀ hΔ
    (S.orderedFirstPolynomial_eq_gridLog_of_summable F cut c hc out grid M.infrared.shell.p
      ω hplateau hsum)

end TiltedIsing.Impl.Transfer

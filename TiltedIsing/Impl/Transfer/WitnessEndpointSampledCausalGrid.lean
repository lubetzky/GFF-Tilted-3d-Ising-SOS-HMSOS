-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledOuterGrid
public import TiltedIsing.Impl.Transfer.LastModeF54SampledSelectedPrefix
import all TiltedIsing.Impl.Transfer.LastModeMovingF54CausalMoment
import all TiltedIsing.Impl.Transfer.LastModeF54SampledSelectedPrefix
import all TiltedIsing.Impl.Transfer.LastModeMovingFullGridLog
import all TiltedIsing.Impl.Transfer.LastModeSourceFormula
import Mathlib.Tactic

/-! # The actual witness pencil on the sampled normalization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; Lemma 5.47 [`lem:one-insertion-rg`]. The literal marked pencil
on the physical moving cutoff is transported through the canonical
sampled normalization. For every mark it uses the same quadratic
logarithm, selected kinetic factor and ultraviolet scalar as the
zero-source polynomial. The marked grid representative retains the
first-step anchored bound. -/
theorem LastModeMovingCoordinates.sampledMarkedPencil_eq_causalGridMoment_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ}
    (P₀ : AdaptedInfraredCutoffData) (Hflow : SourceCriticalHistory) (S : LastModeMovingCoordinates T y)
    (F : Finset FirstSourceEdge)
    (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0) {n d : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (ω : Fin S.discarded → Fin 2)
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1)
    (hCenter : ∀ ν, P₀.shell.p ν = physicalDispersionPointCoordinates
      (sourceFastSetup S.family S.member) ν)
    (hCut : adaptedInfraredCutoff P₀ 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (hSymbol : P₀.shell.D = physicalDressedDispersion (sourceFastSetup S.family S.member))
    (hActive : ∀ i, 0 < adaptedInfraredCutoff P₀ 0
      (physicalTorusChartDifference (S.discardedMomentum i) (P₀.shell.p (ω i))))
    (hp : ∀ ν, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ν)).val = 1)
    (hNear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (P₀.shell.p ν)) (S.mode ν))
    (hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (P₀.shell.p ν))
    (hStop : ∀ j ≤ S.J + 1, ∀ ν, adaptedInfraredCutoff P₀ j (S.q ν) = 1)
    {a₀ ρQ q₀ : ℝ} (hρQ : 0 ≤ ρQ)
    (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (Q : WitnessMovingRetainedAlgebra T y S.family S.member)
    (hQ : HasBalancedMovingInsertionRepresentative cut y S.family S.member a₀ ρQ x Q q₀) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet P₀ Hflow.lambda)
    (∀ j, 0 < R.Z j) →
    S.scale = (Real.sqrt ((T.scale : ℝ) / R.Z S.J) : ℂ) →
    (∀ j < S.J, ∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 →
      adaptedInfraredCutoff P₀ (j + 1) q ≠ 0 →
      let L := linearDispersion P₀.shell ν q
      let E := localDispersion P₀.shell ν q - L
      ((R.Z j : ℂ) * L + E ≠ 0) ∧
        ((R.Z j : ℂ) * (1 + (R.z (j + 1) : ℂ) * (adaptedInfraredCutoff P₀ (j + 1) q : ℂ)) *
          L + E ≠ 0)) →
    let P := sourceFastSetup S.family S.member
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgDressedFourierDispersion P) (S.mode 0) (S.mode 1)
    ΔD ≠ 0 →
    let V := witnessSpatialInteraction D β ξ hT cut y c out
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional C) V
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U
      (firstSourceOrdinaryLogCoefficient moment j)‖)) →
    let W := ∑' j, firstSourceOrdinaryLogCoefficient moment j
    let C₀ := grassmannScalarPart n W
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid P₀.shell.p
    let a (i : Fin d) :=
      witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let X := NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
      bilinearForm d (Matrix.diagonal a))
    ∃ (k : ℕ) (outQ : Fin (2 * k) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k),
      SpatialKernelColourBalanced outQ Y ∧ singleInsertionNorm outQ a₀ ρQ x Y ≤ q₀ ∧
      let Qgrid := ExteriorAlgebra.map (lastModeSpatialGridMap y (1 / Real.sqrt cut.cutoff.d.1)
        (Real.sqrt cut.cutoff.d.1) outQ grid P₀.shell.p) Y
      ∀ tMark : ℂ,
      let Xmark := X * (1 + tMark • Qgrid)
      let Γ := torusFirstStepModePeriodLattice T
      let θ := (torusFirstStepOrientationCharacter y)⁻¹
      let e := grid.symm ∘ S.discardedGridEmbedding ω
      let sel := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
        Fin.natAdd S.discarded
      let t j := Real.sqrt (R.Z j / R.Z (j + 1))
      let Lquad := ∑ j ∈ Finset.range S.J, ∑ i,
        lastModeGridQuadraticLog P₀ (R.Z j) (R.z (j + 1)) (j + 1) (ω i)
          (physicalTorusChartDifference (S.discardedMomentum i) (P₀.shell.p (ω i)))
      let bare (ν : Fin 2) :=
        let L := linearDispersion P₀.shell ν (S.q ν)
        (T.scale : ℂ) * (L + (localDispersion P₀.shell ν (S.q ν) - L) / (R.Z S.J : ℂ))
      let M := lastModeCausalGridMoment P₀ Γ θ grid R.Z (fun j => R.z (j + 1))
        t S.J (Finset.univ.image e) sel (Real.sqrt (T.scale : ℝ)) Xmark
      let stopped := ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
            ((R.Z S.J : ℂ) / (T.scale : ℂ)) ^ 2 * ΔD) •
          (Complex.exp (C₀ + Lquad) • (M * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare))))
      let card := (Fintype.card_congr S.order.symm).trans (Fintype.card_fin (S.discarded + 2))
      let perm := (finCongr card.symm).trans ((Fintype.equivFin _).symm.trans S.order.symm)
      lastModeMovingStoppedPolynomial T y S.family S.member card
        (lastModeMovingFieldChange T perm S.scale S.scale_ne)
        (S.firstPolynomial D β ξ hT cut.cutoff.weights F 0 * (1 + tMark • Q)) = stopped := by
  intro R hZ hscale hden P ΔD hΔ V C moment hsum W C₀ φ a X
  have hsquare : S.scale ^ 2 = (T.scale : ℂ) / R.Z S.J := by
    rw [hscale, ← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (by positivity) (hZ S.J).le),
      Complex.ofReal_div, Complex.ofReal_natCast]
  obtain ⟨k, outQ, Y, hY, hnorm, hOuter⟩ :=
    S.sampledMarkedPencil_eq_outerGridMoment_of_balancedRepresentative P₀ (R.Z S.J)
      F cut c hc out grid ω hplateau hCenter hCut hSymbol hActive hp hsquare hρQ x Q hQ hΔ hsum
  refine ⟨k, outQ, Y, hY, hnorm, ?_⟩
  intro Qgrid tMark Xmark Γ θ e sel t Lquad bare M stopped card perm
  have hActual := hOuter tMark
  have hProd (J : ℕ) :
      (∏ j ∈ Finset.range J, t j) * Real.sqrt (T.scale : ℝ) =
        Real.sqrt ((T.scale : ℝ) / R.Z J) := by
    induction J with
    | zero => simp [R.Z_zero]
    | succ j ih =>
      rw [Finset.prod_range_succ, mul_right_comm, ih,
        ← Real.sqrt_mul (div_nonneg (by positivity : 0 ≤ (T.scale : ℝ)) (hZ j).le)]
      congr 1
      change (T.scale : ℝ) / R.Z j * (R.Z j / R.Z (j + 1)) = _
      field_simp [(hZ j).ne', (hZ (j + 1)).ne']
  have hscale' : (∏ j ∈ Finset.range S.J, (t j : ℂ)) * (Real.sqrt (T.scale : ℝ) : ℂ) =
      S.scale := by
    rw [hscale, ← Complex.ofReal_prod, ← Complex.ofReal_mul, hProd]
  have hratio (j : ℕ) : R.Z (j + 1) / R.Z j - 1 = R.z (j + 1) := by
    rw [(R.step j).2, mul_comm, mul_div_cancel_right₀ _ (hZ j).ne', add_sub_cancel_left]
  have hpref := S.sampledSelectedMoment_eq_causalPrefix_of_nonzeroDenominators P₀ Hflow ω
    hCenter hCut hNear hActive hq hZ S.J hStop hden grid Xmark (Real.sqrt (T.scale : ℝ))
  dsimp only at hpref
  let τ := finiteVolumeBBFFlavorTwist P₀.shell.p θ
  let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
  let L i := linearDispersion P₀.shell (grid i).1 (q i)
  let E i := localDispersion P₀.shell (grid i).1 (q i) - L i
  let K j := bilinearForm d (Matrix.diagonal fun i => L i + E i / (R.Z j : ℂ))
  let ψ := (Real.sqrt (T.scale : ℝ) : ℂ) • lastModeGridRestriction sel
  let initial := Matrix.diagonal fun i =>
    if i ∈ Finset.univ.image e then (adaptedInfraredCutoff P₀ 0 (q i) : ℂ) /
      localDispersion P₀.shell (grid i).1 (q i) else 0
  let z j := R.Z (j + 1) / R.Z j - 1
  let logSum j := ∑ i, Complex.log (1 + (z j : ℂ) *
    (if i ∈ Finset.univ.image e then (adaptedInfraredCutoff P₀ (j + 1) (q i) : ℂ) else 0) *
      L i / (L i + E i / (R.Z j : ℂ)))
  have hquad : (∑ j ∈ Finset.range S.J, logSum j) = Lquad := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [logSum]
    let f i := Complex.log (1 + (z j : ℂ) *
      (if i ∈ Finset.univ.image e then (adaptedInfraredCutoff P₀ (j + 1) (q i) : ℂ) else 0) *
        L i / (L i + E i / (R.Z j : ℂ)))
    have he : (∑ i : Fin d, f i) = ∑ i ∈ Finset.univ.image e, f i :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
        simp only [f, ite_eq_right hi, mul_zero, zero_mul, zero_div, add_zero, Complex.log_one])).symm
    change (∑ i : Fin d, f i) = _
    rw [he, Finset.sum_image (g := e) (fun i _ j _ he =>
      (S.discardedGridEmbedding ω).injective (grid.symm.injective he))]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    rw [ite_eq_left (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)]
    have hi : grid (e i) = S.discardedGridEmbedding ω i := grid.apply_symm_apply _
    dsimp only [q, L, E]
    rw [hi, S.discardedGridEmbedding_momentum P₀.shell.p,
      lastModeGridQuadraticLog, ite_eq_right (sampled_discardedChartDifference_ne_zero P₀ S hNear i (ω i)),
      show z j = R.z (j + 1) from hratio j]
    rfl
  let t' := fun j => (t j : ℂ)
  let G := criticalCausalShells (criticalHalfCutoff P₀)
    (criticalMatchingShell (criticalHalfCutoff P₀) (adaptedInfraredCutoff P₀ 0) false)
    (fun k => if k = 0 then 0 else z (k - 1)) R.Z false
  let A j := bilinearForm d (Matrix.diagonal fun i =>
    if (adaptedInfraredCutoff P₀ (j + 1) (q i) : ℂ) = 0 then 0 else -(z j : ℂ) * L i)
  let W' := witnessUnnormalizedShellHistory
    (fun j => finiteVolumeBBFGridCovariance Γ τ grid (fun ν q => t' j ^ 2 * G (j + 1) ν q))
    (fun _ => LinearMap.id) (fun j => t' j • LinearMap.id) A
    (finiteVolumeShellMoment (finiteVolumeBBFGridCovariance Γ τ grid (G 0))
      LinearMap.id LinearMap.id Xmark) S.J
  let terminal := Matrix.diagonal fun i =>
    if i ∈ Finset.univ.image e then (R.Z S.J : ℂ) *
      ((adaptedInfraredCutoff P₀ (S.J + 1) (q i) : ℂ) / ((R.Z S.J : ℂ) * L i + E i)) else 0
  have hM : M = finiteVolumeShellMoment terminal LinearMap.id ψ W' := by
    dsimp only [M]
    have hz : (fun j => R.z (j + 1)) = z := funext fun j => (hratio j).symm
    rw [hz]
    unfold lastModeCausalGridMoment
    dsimp only
    rw [witnessUnnormalizedShellHistory_tail]
    have hzero : bilinearForm d (Matrix.diagonal (fun _ : Fin d => (0 : ℂ))) = 0 := by
      simp [bilinearForm]
    simp only [ite_true, one_smul, one_pow, one_mul, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
      hzero, IsNilpotent.exp_zero, mul_one, W', A, Complex.ofReal_eq_zero]
    rfl
  have hmoment :
      finiteVolumeShellMoment initial LinearMap.id (S.scale • lastModeGridRestriction sel) Xmark *
          IsNilpotent.exp (ExteriorAlgebra.map (S.scale • lastModeGridRestriction sel) (K 0)) =
        Complex.exp Lquad • (M * IsNilpotent.exp (ExteriorAlgebra.map ψ (K S.J))) := by
    change finiteVolumeShellMoment initial LinearMap.id
        (((∏ j ∈ Finset.range S.J, (t j : ℂ)) * (Real.sqrt (T.scale : ℝ) : ℂ)) •
          lastModeGridRestriction sel) Xmark *
        IsNilpotent.exp (ExteriorAlgebra.map
          (((∏ j ∈ Finset.range S.J, (t j : ℂ)) * (Real.sqrt (T.scale : ℝ) : ℂ)) •
            lastModeGridRestriction sel) (K 0)) =
        Complex.exp (∑ j ∈ Finset.range S.J, logSum j) •
          (finiteVolumeShellMoment terminal LinearMap.id ψ W' *
            IsNilpotent.exp (ExteriorAlgebra.map ψ (K S.J))) at hpref
    rw [hscale', hquad, ← hM] at hpref
    exact hpref
  have hK₀ : K 0 = bilinearForm d (Matrix.diagonal fun i => localDispersion P₀.shell (grid i).1 (q i)) := by
    simp only [K, R.Z_zero, Complex.ofReal_one, div_one, E, add_sub_cancel]
  have hbare : ExteriorAlgebra.map ψ (K S.J) = bilinearForm 2 (Matrix.diagonal bare) := by
    let selEmb : Fin 2 ↪ Fin d := ⟨sel, grid.symm.injective.comp
      ((S.terminalGridEmbedding ω (Function.Embedding.refl _)).injective.comp
        (Fin.natAdd_injective 2 S.discarded))⟩
    change ExteriorAlgebra.map ((Real.sqrt (T.scale : ℝ) : ℂ) • lastModeGridRestriction selEmb)
      (bilinearForm d (Matrix.diagonal fun i => L i + E i / (R.Z S.J : ℂ))) = _
    rw [lastMode_scaledGridRestriction_diagonal, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
      Complex.ofReal_natCast]
    congr 2
    funext ν
    have hi : grid (sel ν) = (ν, ((torusFirstStepCharacterModeIndex T).symm
        (S.order (Fin.natAdd S.discarded ν)).val)⁻¹) := by
      dsimp only [sel, Function.comp_apply]
      rw [grid.apply_symm_apply, S.terminalGridEmbedding_natAdd]
    have he : q (sel ν) = S.q ν := by
      dsimp only [q]
      rw [hi]
      exact S.selectedGridMomentum_eq P₀.shell.p ν (hq ν)
    change (T.scale : ℂ) * (L (sel ν) + E (sel ν) / (R.Z S.J : ℂ)) = _
    dsimp only [L, E, bare]
    rw [he, hi]
  rw [hK₀, hbare] at hmoment
  dsimp only [stopped]
  rw [hActual, hmoment, Complex.exp_add]
  simp only [smul_smul, mul_assoc]
  rfl

end TiltedIsing.Impl.Transfer

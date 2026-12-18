-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCausalMoment
public import TiltedIsing.Impl.Transfer.LastModeMovingSelectedShell
import all TiltedIsing.Impl.Transfer.LastModeMovingGrid
import TiltedIsing.Impl.Transfer.LastModeMovingSpectatorFubini
import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
import TiltedIsing.Impl.RG.CriticalFlowMatchingShell
import Mathlib.Tactic

/-! # Exact Gaussian prefix on the physical sampled normalization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers

private theorem sampled_shellCutoff_eq_zero_off_discardedGrid
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (D : AdaptedInfraredCutoffData) (ω : Fin S.discarded → Fin 2)
    (hCenter : ∀ ν, D.shell.p ν = physicalDispersionPointCoordinates
      (sourceFastSetup S.family S.member) ν)
    (hCut : adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (hActive : ∀ i, 0 < adaptedInfraredCutoff D 0
      (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))))
    {last : ℕ} (hplateau : ∀ j ≤ last, ∀ ν, adaptedInfraredCutoff D j
      (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) = 1)
    (a : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (ha : a ∉ Set.range (S.discardedGridEmbedding ω)) (j : ℕ) (hj : j < last) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    adaptedInfraredShellCutoff D j (finiteVolumeBBFGridMomentum Γ τ a) = 0 := by
  intro Γ τ
  let q := finiteVolumeBBFGridMomentum Γ τ a
  change adaptedInfraredShellCutoff D j q = 0
  rcases lastMode_discardedGrid_complement_of_chart S D ω hCenter hCut hActive a ha
      (hplateau 0 (Nat.zero_le _)) with h | h
  · have hf (k : ℕ) : adaptedInfraredCutoff D k q = 0 :=
      le_antisymm ((lastMode_adaptedCutoff_le_outer _ k q).trans_eq h)
        (infraredCutoff_value_bounds _ _).1
    simp only [adaptedInfraredShellCutoff, hf, sub_zero]
  · have hq : q = _ := h.2
    rw [adaptedInfraredShellCutoff, hq, hplateau j hj.le, hplateau (j + 1) hj, sub_self]

private theorem sampled_selectedMoment_eq_bareMatchingShell
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (D : AdaptedInfraredCutoffData) (ω : Fin S.discarded → Fin 2)
    (hCenter : ∀ ν, D.shell.p ν = physicalDispersionPointCoordinates
      (sourceFastSetup S.family S.member) ν)
    (hCut : adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (hActive : ∀ i, 0 < adaptedInfraredCutoff D 0
      (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))))
    (hplateau : ∀ j ≤ 1, ∀ ν, adaptedInfraredCutoff D j
      (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 2) (X : Algebra d) :
    let Γ := torusFirstStepModePeriodLattice T
    let P := D
    let τ := finiteVolumeBBFFlavorTwist P.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let G j := Matrix.diagonal fun i =>
      if i ∈ Finset.univ.image e then (adaptedInfraredCutoff P j (q i) : ℂ) /
        localDispersion P.shell (grid i).1 (q i) else 0
    let C := finiteVolumeBBFGridCovariance Γ τ grid
      (criticalMatchingShell (criticalHalfCutoff P) (adaptedInfraredCutoff P 0) false)
    finiteVolumeShellMoment (G 0) LinearMap.id ψ X =
      finiteVolumeShellMoment (G 1) LinearMap.id ψ
        (finiteVolumeShellMoment C LinearMap.id LinearMap.id X) := by
  classical
  intro Γ P τ e q G C
  have hcov : G 0 = C + G 1 := by
    dsimp only [G, C, finiteVolumeBBFGridCovariance]
    rw [Matrix.diagonal_add]
    apply congrArg Matrix.diagonal
    funext i
    let f := localDispersion P.shell (grid i).1 (q i)
    rw [criticalMatchingShell_halfCutoff]
    change (if i ∈ Finset.univ.image e then _ / f else 0) =
      (adaptedInfraredShellCutoff P 0 (q i) : ℂ) / f +
        (if i ∈ Finset.univ.image e then _ / f else 0)
    by_cases hi : i ∈ Finset.univ.image e
    · rw [ite_eq_left hi, ite_eq_left hi, ← add_div, adaptedInfraredShellCutoff, Complex.ofReal_sub,
        sub_add_cancel]
    · have ha : grid i ∉ Set.range (S.discardedGridEmbedding ω) := by
        intro h
        obtain ⟨j, hj⟩ := h
        exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, grid.symm_apply_eq.mpr hj⟩)
      have hz := sampled_shellCutoff_eq_zero_off_discardedGrid S D ω hCenter hCut hActive hplateau
        (grid i) ha 0 (by decide)
      change adaptedInfraredShellCutoff P 0 (q i) = 0 at hz
      simp [hi, hz]
  rw [hcov, lastMode_selectedMoment_add_covariance]

private theorem sampled_discardedChartDifference_ne_zero
    {T : RGTorusShape} {y : Fin 3 → ℂ}
    (D : AdaptedInfraredCutoffData) (S : LastModeMovingCoordinates T y)
    (hNear : ∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (D.shell.p ω)) (S.mode ω))
    (i : Fin S.discarded) (ω : Fin 2) :
    physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p ω) ≠ 0 := by
  intro hq
  let k := S.discardedMomentum i
  let p := D.shell.p ω
  obtain ⟨a, b, hperiod⟩ := physicalTorusChartDifference_reconstruct_shell k p
  rw [show physicalTorusChartDifference k p = 0 from hq, add_zero] at hperiod
  have hp : rgFourierProjection k = rgFourierProjection p := by
    have h (m : ℤ) : ((2 * Real.pi * (m : ℝ) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [show 2 * Real.pi * (m : ℝ) = m • (2 * Real.pi) by rw [zsmul_eq_mul, mul_comm],
        AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    rw [hperiod]
    apply Prod.ext <;> simp [rgFourierProjection, h]
  have hg := torusFirstStepActualModeMomentum_mem_rgKasteleynGrid T y
    ((torusFirstStepCharacterModeIndex T).symm (S.order (Fin.castAdd 2 i)).val)
  have hs : S.mode ω = rgFourierProjection k := by
    have hle := (hNear ω).2 (rgFourierProjection k) hg
    change dist (S.mode ω) (rgFourierProjection p) ≤
      dist (rgFourierProjection k) (rgFourierProjection p) at hle
    rw [← hp, dist_self] at hle
    exact dist_le_zero.mp hle
  have hmode (j : Fin 2) : S.mode j = rgFourierProjection
      (torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm
        (S.order (Fin.natAdd S.discarded j)).val)) := by
    simp only [LastModeMovingCoordinates.mode, LastModeMovingCoordinates.momentum,
      Equiv.symm_apply_apply]
  rw [hmode ω] at hs
  have hi := (lastMode_actualMomentum_injective T y) hs
  have horder := S.order.injective
    (Subtype.ext ((torusFirstStepCharacterModeIndex T).symm.injective hi))
  have hval := congrArg Fin.val horder
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The actual kinetic transport with the sampled normalization,
starting with the bare matching annulus. The scalar is the sum
of discarded log ratios, and the two selected fields are never
inverted (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.sampledSelectedMoment_eq_causalPrefix_of_nonzeroDenominators
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (D : AdaptedInfraredCutoffData) (Hflow : SourceCriticalHistory)
    (ω : Fin S.discarded → Fin 2)
    (hCenter : ∀ ν, D.shell.p ν = physicalDispersionPointCoordinates
      (sourceFastSetup S.family S.member) ν)
    (hCut : adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (hNear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (D.shell.p ν)) (S.mode ν))
    (hActive : ∀ i, 0 < adaptedInfraredCutoff D 0
      (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))))
    (hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) :
    let Nrm := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    (∀ j, 0 < Nrm.Z j) →
    ∀ J,
      (∀ j ≤ J + 1, ∀ ν, adaptedInfraredCutoff D j (S.q ν) = 1) →
      (∀ j < J, ∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D (j + 1) q ≠ 0 →
        let L := linearDispersion D.shell ν q
        let R := localDispersion D.shell ν q - L
        ((Nrm.Z j : ℂ) * L + R ≠ 0) ∧
        ((Nrm.Z j : ℂ) * (1 + (Nrm.z (j + 1) : ℂ) * (adaptedInfraredCutoff D (j + 1) q : ℂ)) *
          L + R ≠ 0)) →
      ∀ {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
        (X : Algebra d) (c : ℂ),
      let Γ := torusFirstStepModePeriodLattice T
      let P := D
      let τ := finiteVolumeBBFFlavorTwist P.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      let e := grid.symm ∘ S.discardedGridEmbedding ω
      let dsc := Finset.univ.image e
      let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
      let Z := Nrm.Z
      let z j := Z (j + 1) / Z j - 1
      let χ j i := (adaptedInfraredCutoff P j (q i) : ℂ)
      let L i := linearDispersion P.shell (grid i).1 (q i)
      let R i := localDispersion P.shell (grid i).1 (q i) - L i
      let initial := Matrix.diagonal fun i =>
        if i ∈ dsc then χ 0 i / localDispersion P.shell (grid i).1 (q i) else 0
      let terminal j := Matrix.diagonal fun i =>
        if i ∈ dsc then (Z j : ℂ) * (χ (j + 1) i / ((Z j : ℂ) * L i + R i)) else 0
      let logRatio j := ∑ i,
        Complex.log (1 + (z j : ℂ) * (if i ∈ dsc then χ (j + 1) i else 0) *
          L i / (L i + R i / (Z j : ℂ)))
      let g := criticalCausalShells (criticalHalfCutoff P)
        (criticalMatchingShell (criticalHalfCutoff P) (adaptedInfraredCutoff P 0) false)
        (fun j => if j = 0 then 0 else z (j - 1)) Z false
      let t j := (Real.sqrt (Z j / Z (j + 1)) : ℂ)
      let C j := finiteVolumeBBFGridCovariance Γ τ grid (fun ν q => t j ^ 2 * g (j + 1) ν q)
      let A j := bilinearForm d (Matrix.diagonal (fun i =>
        if χ (j + 1) i = 0 then 0 else -(z j : ℂ) * L i))
      let bare := finiteVolumeShellMoment (finiteVolumeBBFGridCovariance Γ τ grid (g 0))
        LinearMap.id LinearMap.id X
      let W := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id)
        (fun j => t j • LinearMap.id) A bare
      let sel := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
        Fin.natAdd S.discarded
      let ψ c := c • lastModeGridRestriction sel
      let K j := bilinearForm d (Matrix.diagonal fun i => L i + R i / (Z j : ℂ))
      let read C (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 2) (X : Algebra d) K :=
        finiteVolumeShellMoment C LinearMap.id ψ X *
          IsNilpotent.exp (ExteriorAlgebra.map ψ K)
      read initial (ψ ((∏ j ∈ Finset.range J, t j) * c)) X (K 0) =
        Complex.exp (∑ j ∈ Finset.range J, logRatio j) • read (terminal J) (ψ c) (W J) (K J) := by
  classical
  intro Nrm hZ J hplateau hden d grid X c Γ P τ e dsc q Z z χ L R initial terminal logRatio g t C A
    bare W sel ψ K read
  have hZ₀ : Z 0 = 1 := Nrm.Z_zero
  have hz (j : ℕ) : z j = Nrm.z (j + 1) := by
    change Nrm.Z (j + 1) / Nrm.Z j - 1 = _
    rw [(Nrm.step j).2, mul_comm, mul_div_cancel_right₀ _ (hZ j).ne', add_sub_cancel_left]
  let H : FiniteTorusPrescribedHistory :=
    { nu := fun j ν => (infraredScale (criticalHalfCutoff D).shell j : ℂ) * (Hflow.q j).1 ν
      z := fun j => Nrm.z j
      lambda := fun j => Hflow.lambda j
      Z := fun j => Z j
      fieldScale := t
      Z_zero := by exact_mod_cast hZ₀
      Z_ne_zero := fun j => Complex.ofReal_ne_zero.mpr (hZ j).ne'
      z_recursion := fun j => by exact_mod_cast (Nrm.step j).2
      fieldScale_sq := fun j => by
        change (Real.sqrt (Z j / Z (j + 1)) : ℂ) ^ 2 * Z (j + 1) = Z j
        rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (hZ j).le (hZ (j + 1)).le),
          ← Complex.ofReal_mul, div_mul_cancel₀ _ (hZ (j + 1)).ne'] }
  have hrestrict (i : Fin d) (hi : i ∉ Set.range sel) (u : ℂ) :
      ψ u (blackVector i) = 0 ∧ ψ u (whiteVector i) = 0 := by
    have hn (ν : Fin 2) : sel ν ≠ i := fun he => hi ⟨ν, he⟩
    simp [ψ, lastModeGridRestriction, hn, firstStepGaussianLinearGeneratorMap_black,
      firstStepGaussianLinearGeneratorMap_white]
  have hdisjoint (i : Fin d) (hi : i ∈ dsc) : i ∉ Set.range sel := by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi
    rintro ⟨ν, hν⟩
    let E := S.terminalGridEmbedding ω (Function.Embedding.refl _)
    change grid.symm (E (Fin.natAdd S.discarded ν)) = grid.symm (S.discardedGridEmbedding ω m)
      at hν
    have h := grid.symm.injective hν
    have hm : E (Fin.castAdd 2 m) = S.discardedGridEmbedding ω m :=
      S.terminalGridEmbedding_castAdd ω (Function.Embedding.refl _) m
    have hh := congrArg Fin.val (E.injective (h.trans hm.symm))
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hh
    omega
  have hsel (j : ℕ) (hj : j ≤ J + 1) (i : Fin d) (hi : adaptedInfraredCutoff P j (q i) = 0) :
      i ∉ Set.range sel := by
    rintro ⟨ν, rfl⟩
    have he : q (sel ν) = S.q ν := by
      change finiteVolumeBBFGridMomentum Γ τ
        (grid (grid.symm (S.terminalGridEmbedding ω (Function.Embedding.refl _)
          (Fin.natAdd S.discarded ν)))) = S.q ν
      rw [grid.apply_symm_apply, S.terminalGridEmbedding_natAdd]
      exact S.selectedGridMomentum_eq P.shell.p ν (hq ν)
    rw [he, hplateau j hj ν] at hi
    exact one_ne_zero hi
  have hplateau' (j : ℕ) (hj : j ≤ J + 1) (ν : Fin 2) :
      adaptedInfraredCutoff P j (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (P.shell.p ν)) = 1 := by
    rw [← hq ν]
    exact hplateau j hj ν
  have hbase (u : ℂ) :
      read initial (ψ u) X (K 0) = read (terminal 0) (ψ u) (W 0) (K 0) := by
    have h := sampled_selectedMoment_eq_bareMatchingShell S D ω hCenter hCut hActive
      (fun k hk ν => hplateau' k (hk.trans (Nat.succ_le_succ (Nat.zero_le J))) ν) grid (ψ u) X
    have he : (Matrix.diagonal fun i =>
        if i ∈ dsc then χ 1 i / localDispersion P.shell (grid i).1 (q i) else 0) = terminal 0 := by
      simp only [terminal, hZ₀, Complex.ofReal_one, one_mul, R, add_sub_cancel]
    change finiteVolumeShellMoment initial LinearMap.id (ψ u) X =
      finiteVolumeShellMoment (Matrix.diagonal fun i =>
        if i ∈ dsc then χ 1 i / localDispersion P.shell (grid i).1 (q i) else 0)
        LinearMap.id (ψ u) bare at h
    rw [he] at h
    unfold read
    rw [h]
    rfl
  have hstep (j : ℕ) (hj : j < J) (u : ℂ) :
      read (terminal j) (ψ (t j * u)) (W j) (K j) =
        Complex.exp (logRatio j) • read (terminal (j + 1)) (ψ u) (W (j + 1)) (K (j + 1)) := by
    let G i := criticalAbsorbedShell P (j + 1) (Z j) (z j) false (grid i).1 (q i)
    have hG (i : Fin d) (hi : i ∉ dsc) : G i = 0 := by
      have hnot : grid i ∉ Set.range (S.discardedGridEmbedding ω) := by
        rintro ⟨m, hm⟩
        exact hi (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, grid.symm_apply_eq.mpr hm⟩)
      have h := sampled_shellCutoff_eq_zero_off_discardedGrid S D ω hCenter hCut hActive hplateau'
        (grid i) hnot (j + 1) (Nat.succ_lt_succ hj)
      change adaptedInfraredShellCutoff P (j + 1) (q i) = 0 at h
      simp only [G, criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, h,
        Complex.ofReal_zero, zero_div, mul_zero]
    have hnoise : C j = t j ^ 2 • Matrix.diagonal G := by
      dsimp only [C, finiteVolumeBBFGridCovariance]
      rw [← Matrix.diagonal_smul]
      apply congrArg Matrix.diagonal
      funext i
      rw [show g (j + 1) (grid i).1 (q i) = G i by
        simp only [G, g, criticalCausalShells, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
          criticalAbsorbedShell_halfCutoff]]
      rfl
    have hDen (i : Fin d) (hi : i ∈ dsc) (hc : χ (j + 1) i ≠ 0) :
        ((Z j : ℂ) * L i + R i ≠ 0) ∧
          ((Z j : ℂ) * (1 + (z j : ℂ) * χ (j + 1) i) * L i + R i ≠ 0) := by
      have hqi : q i ≠ 0 := by
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi
        change finiteVolumeBBFGridMomentum Γ τ (grid (grid.symm (S.discardedGridEmbedding ω m))) ≠ 0
        rw [grid.apply_symm_apply, S.discardedGridEmbedding_momentum]
        exact sampled_discardedChartDifference_ne_zero D S hNear m (ω m)
      rw [hz j]
      exact hden j hj (grid i).1 (q i) hqi (fun he => hc (Complex.ofReal_eq_zero.mpr he))
    have h := lastMode_selectedMoment_withKinetic_eq_nextShellAt_of_nonzero
      P H Z hZ (fun _ => rfl) j (j + 1) (fun i => (grid i).1) q dsc (ψ u)
      (fun i hi => hrestrict i (hdisjoint i hi) u)
      (fun i hi => hrestrict i (hsel (j + 1) (Nat.succ_le_succ hj.le) i hi) u) (W j)
    have hμ (i : Fin d) (hi : (if i ∈ dsc then χ (j + 1) i else 0) ≠ 0) :
        (Z j : ℂ) * L i + R i ≠ 0 := by
      have hs : i ∈ dsc := by by_contra hx; simp [hx] at hi
      rw [ite_eq_left hs] at hi
      exact (hDen i hs hi).1
    have hν (i : Fin d) (hi : (if i ∈ dsc then χ (j + 1) i else 0) ≠ 0) :
        (Z j : ℂ) * (1 + (z j : ℂ) * (if i ∈ dsc then χ (j + 1) i else 0)) * L i + R i ≠ 0 := by
      have hs : i ∈ dsc := by by_contra hx; simp [hx] at hi
      rw [ite_eq_left hs] at hi ⊢
      exact (hDen i hs hi).2
    let cov l := Matrix.diagonal fun i => (Z (j + l) : ℂ) *
      ((if i ∈ dsc then χ (j + 1 + l) i else 0) / ((Z (j + l) : ℂ) * L i + R i))
    have hcut (l : ℕ) : cov l = terminal (j + l) := by
      dsimp only [cov, terminal]
      apply congrArg Matrix.diagonal
      funext i
      rw [show j + 1 + l = j + l + 1 by omega]
      split_ifs <;> simp
    have h' := h hμ hν hG
    change read (cov 0) (t j • ψ u) (W j) (K j) =
      Complex.exp (logRatio j) • read (cov 1) (ψ u)
        (finiteVolumeShellMoment (t j ^ 2 • Matrix.diagonal G) LinearMap.id
          (t j • LinearMap.id) (W j * IsNilpotent.exp (A j))) (K (j + 1)) at h'
    rw [hcut 0, hcut 1, ← hnoise] at h'
    simpa only [Nat.add_zero, W, witnessUnnormalizedShellHistory, ψ, smul_smul] using h'
  have hprefix (k : ℕ) (hk : k ≤ J) (u : ℂ) :
      read initial (ψ ((∏ j ∈ Finset.range k, t j) * u)) X (K 0) =
        Complex.exp (∑ j ∈ Finset.range k, logRatio j) • read (terminal k) (ψ u) (W k) (K k) := by
    induction k generalizing u with
    | zero => simpa only [Finset.range_zero, Finset.prod_empty, one_mul, Finset.sum_empty,
        Complex.exp_zero, one_smul] using hbase u
    | succ j ih =>
      rw [Finset.prod_range_succ, mul_assoc, ih (Nat.le_of_succ_le hk), hstep j (Nat.lt_of_succ_le hk),
        Finset.sum_range_succ, Complex.exp_add, smul_smul]
  exact hprefix J le_rfl c

end TiltedIsing.Impl.Transfer

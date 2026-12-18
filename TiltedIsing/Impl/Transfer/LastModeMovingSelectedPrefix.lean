-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSelectedShell
import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution

/-! # Exact exterior polynomial on the moving causal prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge

/-- The two denominators used when integrating a discarded mode through
scale `j` on the actual matched history (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def LastModePrefixDenominatorsNonzero
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (J : ℕ) : Prop :=
  let D := M.infrared
  let Z := M.bulk.referenceNormalization
  let z j := Z (j + 1) / Z j - 1
  ∀ j < J, ∀ ν q, q ≠ 0 → adaptedInfraredCutoff D (j + 1) q ≠ 0 →
    let L := linearDispersion D.shell ν q
    let R := localDispersion D.shell ν q - L
    ((Z j : ℂ) * L + R ≠ 0) ∧
      ((Z j : ℂ) * (1 + (z j : ℂ) * (adaptedInfraredCutoff D (j + 1) q : ℂ)) * L + R ≠ 0)

/-- The local bound for a fixed matched symbol gives nonvanishing on each
active discarded annulus of the prefix. -/
theorem LastModeMatchedDispersion.prefixDenominatorsNonzero_of_smallRatios
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ J,
      (∀ j < J, |M.bulk.referenceNormalization (j + 1) /
        M.bulk.referenceNormalization j - 1| ≤ ε) →
      LastModePrefixDenominatorsNonzero M J := by
  let D := criticalHalfCutoff M.infrared
  obtain ⟨ε, a, hε, _, ha, _, hden⟩ := lastMode_activeDenominator_lower_of_smallHistory D
  refine ⟨ε, hε, ?_⟩
  intro J hratio
  unfold LastModePrefixDenominatorsNonzero
  intro P Z z j hj ν q hq hχ L R
  let z' k := if k = 0 then 0 else z (k - 1)
  have hZ (k : ℕ) : 0 < Z k := M.bulk.referenceNormalization_pos k
  have hZ₀ : Z 0 = 1 := by exact_mod_cast (show (Z 0 : ℂ) = 1 from M.torusHistory.Z_zero)
  have hz (k : ℕ) : Z (k + 1) = Z k * (1 + z' (k + 1)) := by
    simp only [z', Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    dsimp only [z]
    field_simp [(hZ k).ne']
    ring
  have hb (k : ℕ) (hk : k ≤ j) : |z' k| ≤ ε := by
    cases k with
    | zero => simpa [z'] using hε.le
    | succ k =>
        simpa only [z', Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] using
          (hratio k ((Nat.lt_of_succ_le hk).trans hj))
  have hχ' : adaptedInfraredCutoff D j q ≠ 0 := by
    rw [show D = criticalHalfCutoff P from rfl, criticalHalfCutoff_cutoff]
    exact hχ
  have hqpos := (norm_pos_iff.mpr hq).trans_le (momentumProductNorm_le q)
  have hnonzero (v : ℝ) (hv : |v| ≤ ε) : (Z j : ℂ) *
      (1 + (v : ℂ) * (adaptedInfraredCutoff P (j + 1) q : ℂ)) * L + R ≠ 0 := by
    have h := hden z' Z hZ₀ hz j hb ν q hq hχ' v hv
    rw [show D = criticalHalfCutoff P from rfl, criticalHalfCutoff_cutoff] at h
    exact norm_pos_iff.mp ((mul_pos (mul_pos ha (hZ j)) hqpos).trans_le h)
  refine ⟨?_, hnonzero _ (hratio j hj)⟩
  simpa only [Complex.ofReal_zero, zero_mul, add_zero, mul_one] using
    hnonzero 0 (by simpa using hε.le)

set_option backward.isDefEq.respectTransparency false in
/-- Starting with the compensated grid polynomial, integrate the bare
annulus and all causal shells while retaining the two selected modes.
The discarded determinant ratios are scalar and the selected bare
quadratic is transported in the same field units as the terminal
interaction. This identity permits singular selected eigenvalues
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.selectedMoment_eq_causalPrefix_of_nonzeroDenominators
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hNear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν))
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) :
    ∀ J,
      (∀ j ≤ J + 1, ∀ ν, adaptedInfraredCutoff M.infrared j (S.q ν) = 1) →
      LastModePrefixDenominatorsNonzero M J →
      ∀ {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
        (X : Algebra d) (c : ℂ),
      let Γ := torusFirstStepModePeriodLattice T
      let P := M.infrared
      let τ := finiteVolumeBBFFlavorTwist P.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      let e := grid.symm ∘ S.discardedGridEmbedding ω
      let dsc := Finset.univ.image e
      let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
      let Z := M.bulk.referenceNormalization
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
      let t := M.torusHistory.fieldScale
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
  intro J hplateau hden d grid X c Γ P τ e dsc q Z z χ L R initial terminal logRatio g t C A
    bare W sel ψ K read
  have hZ (j : ℕ) : 0 < Z j := M.bulk.referenceNormalization_pos j
  have hZ₀ : Z 0 = 1 := by exact_mod_cast (show (Z 0 : ℂ) = 1 from M.torusHistory.Z_zero)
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
    have h := S.selectedMoment_eq_bareMatchingShell M ω hP hχ hActive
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
      have h := S.shellCutoff_eq_zero_off_discardedGrid M ω hP hχ hActive hplateau'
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
        exact lastMode_discardedChartDifference_ne_zero M S hNear m (ω m)
      exact hden j hj (grid i).1 (q i) hqi (fun he => hc (Complex.ofReal_eq_zero.mpr he))
    have h := lastMode_selectedMoment_withKinetic_eq_nextShellAt_of_nonzero
      P M.torusHistory Z hZ (fun _ => rfl) j (j + 1) (fun i => (grid i).1) q dsc (ψ u)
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

/-- The fixed-symbol ratio threshold suffices for the exact causal prefix. -/
theorem LastModeMovingCoordinates.selectedMoment_eq_causalPrefix_of_smallRatios
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hNear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν))
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ J,
      (∀ j ≤ J + 1, ∀ ν, adaptedInfraredCutoff M.infrared j (S.q ν) = 1) →
      (∀ j < J, |M.bulk.referenceNormalization (j + 1) /
        M.bulk.referenceNormalization j - 1| ≤ ε) →
      ∀ {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
        (X : Algebra d) (c : ℂ),
      let Γ := torusFirstStepModePeriodLattice T
      let P := M.infrared
      let τ := finiteVolumeBBFFlavorTwist P.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      let e := grid.symm ∘ S.discardedGridEmbedding ω
      let dsc := Finset.univ.image e
      let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
      let Z := M.bulk.referenceNormalization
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
      let t := M.torusHistory.fieldScale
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
  obtain ⟨ε, hε, hden⟩ := M.prefixDenominatorsNonzero_of_smallRatios
  refine ⟨ε, hε, ?_⟩
  intro J hplateau hr
  exact S.selectedMoment_eq_causalPrefix_of_nonzeroDenominators
    M ω hP hχ hNear hActive hq J hplateau (hden J hr)

end TiltedIsing.Impl.Transfer

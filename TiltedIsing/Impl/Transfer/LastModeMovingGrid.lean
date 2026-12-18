-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingShellHistory
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.Transfer.WitnessLastModeTorusVolume
import TiltedIsing.Impl.Transfer.WitnessMovingCutoffRange
import TiltedIsing.Impl.Transfer.LastModeStoppedQuadratic
import TiltedIsing.Impl.RG.DressedDispersionShellDerivation
import TiltedIsing.Impl.RG.CriticalFlowMatchingShell
import Mathlib.Tactic

/-! # The discarded moving modes on the shifted flavour grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers

/-- Insert each actual discarded mode into its assigned flavour grid. The
inverse character accounts for the signed physical momentum convention
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def LastModeMovingCoordinates.discardedGridEmbedding
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (ω : Fin S.discarded → Fin 2) :
    Fin S.discarded ↪ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T) where
  toFun i := (ω i, ((torusFirstStepCharacterModeIndex T).symm
    (S.order (Fin.castAdd 2 i)).val)⁻¹)
  inj' := by
    intro i j h
    have hchar := congrArg (fun a : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T) => a.2⁻¹) h
    simp only [inv_inv] at hchar
    have hslow := (torusFirstStepCharacterModeIndex T).symm.injective hchar
    have horder := S.order.injective (Subtype.ext hslow)
    exact Fin.ext (congrArg (fun k : Fin (S.discarded + 2) => k.val) horder)

private theorem lastMode_chartDifference_coord_mem (u : ℝ) :
    u - 2 * Real.pi * (⌊(u + Real.pi) / (2 * Real.pi)⌋ : ℤ) ∈
      Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
  let n : ℤ := ⌊(u + Real.pi) / (2 * Real.pi)⌋
  have h₁ : (n : ℝ) * (2 * Real.pi) ≤ u + Real.pi :=
    (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _)
  have h₂ : u + Real.pi < ((n : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one _)
  change -Real.pi ≤ u - 2 * Real.pi * n ∧ u - 2 * Real.pi * n < -Real.pi + 2 * Real.pi
  constructor <;> linarith

private theorem lastMode_shiftedGridMomentum_eq_chartDifference
    (T : RGTorusShape) (y : Fin 3 → ℂ) (p : Fin 2 → ℝ × ℝ) (ω : Fin 2)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    finiteVolumeBBFGridMomentum Γ τ (ω, η⁻¹) =
      physicalTorusChartDifference (torusFirstStepActualModeMomentum y η) (p ω) := by
  intro Γ τ
  let α := infraredShiftedCharacter Γ (τ ω) η⁻¹
  let x := infraredCharacterMomentum α
  let k := torusFirstStepActualModeMomentum y η
  let q := physicalTorusChartDifference k (p ω)
  change x = q
  have hx : rgFourierProjection (p ω + x) = rgFourierProjection k :=
    witnessLastMode_flavourMomentum_eq_actual T y p ω η
  have hq : rgFourierProjection (p ω + q) = rgFourierProjection k := by
    obtain ⟨a, b, hab⟩ := physicalTorusChartDifference_reconstruct_shell k (p ω)
    have h (m : ℤ) : ((2 * Real.pi * (m : ℝ) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [show 2 * Real.pi * (m : ℝ) = m • (2 * Real.pi) by rw [zsmul_eq_mul, mul_comm],
        AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    change k = p ω + q + _ at hab
    rw [hab]
    apply Prod.ext <;> simp [rgFourierProjection, h]
  have hadd (u : ℝ × ℝ) :
      rgFourierProjection (p ω + u) = rgFourierProjection (p ω) + rgFourierProjection u := by
    apply Prod.ext <;> simp [rgFourierProjection]
  have heq := hx.trans hq.symm
  rw [hadd, hadd] at heq
  have h := add_left_cancel heq
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have harg (v : ℂ) : -v.arg ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    ⟨by linarith [Complex.arg_le_pi v], by linarith [Complex.neg_pi_lt_arg v]⟩
  apply Prod.ext
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (harg (α (1, 0)))
      (lastMode_chartDifference_coord_mem (k.1 - (p ω).1))).mp (congrArg Prod.fst h)
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (harg (α (0, 1)))
      (lastMode_chartDifference_coord_mem (k.2 - (p ω).2))).mp (congrArg Prod.snd h)

/-- The chart displacement of each actual discarded mode is the literal
shifted flavour-grid momentum. Both conventions choose the same half-open
Brillouin interval, including on its boundary (§5.5.2 [`sec:finite-volume-sources`]). -/
theorem LastModeMovingCoordinates.discardedGridEmbedding_momentum
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (p : Fin 2 → ℝ × ℝ) (ω : Fin S.discarded → Fin 2) (i : Fin S.discarded) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    finiteVolumeBBFGridMomentum Γ τ (S.discardedGridEmbedding ω i) =
      physicalTorusChartDifference (S.discardedMomentum i) (p (ω i)) :=
  lastMode_shiftedGridMomentum_eq_chartDifference T y p (ω i)
    ((torusFirstStepCharacterModeIndex T).symm (S.order (Fin.castAdd 2 i)).val)

/-- Every positive outer-cutoff grid mode other than the two selected
physical modes occurs in the discarded embedding, in its unique active
flavour. This identifies the support relevant to the shell transfer
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedGridEmbedding_mem_range_of_positive_of_chart
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (D : AdaptedInfraredCutoffData) (ω : Fin S.discarded → Fin 2)
    (hcenter : ∀ ν, D.shell.p ν =
      physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν)
    (hcut : adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (hActive : ∀ i, 0 < adaptedInfraredCutoff D 0
      (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))))
    (a : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let m := torusFirstStepCharacterModeIndex T (a.2)⁻¹
    (∀ ν, m ≠ (S.order (Fin.natAdd S.discarded ν)).val) →
    0 < adaptedInfraredCutoff D 0 (finiteVolumeBBFGridMomentum Γ τ a) →
    a ∈ Set.range (S.discardedGridEmbedding ω) := by
  intro Γ τ m hSelected hCut
  let η := a.2⁻¹
  let k := torusFirstStepActualModeMomentum y η
  let c (ν : Fin 2) := physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member)
    (physicalTorusChartDifference k (physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν))
  have hc (ν : Fin 2) : adaptedInfraredCutoff D 0
      (physicalTorusChartDifference k (D.shell.p ν)) = c ν := by
    rw [hcut, hcenter]
  have hq : finiteVolumeBBFGridMomentum Γ τ a =
      physicalTorusChartDifference k (D.shell.p a.1) := by
    simpa only [η, inv_inv, Prod.eta] using
      lastMode_shiftedGridMomentum_eq_chartDifference T y D.shell.p a.1 η
  have ha : 0 < c a.1 := by rwa [hq, hc] at hCut
  have hnon (ν : Fin 2) : 0 ≤ c ν := by
    rw [← hc]
    exact (infraredCutoff_value_bounds _ _).1
  have hm : 0 < witnessMovingModeCutoff T y (sourceFastSetup S.family S.member) m := by
    have hval : witnessMovingModeCutoff T y (sourceFastSetup S.family S.member) m = c 0 + c 1 := by
      rw [witnessMovingModeCutoff]
      change physicalDispersionCutoff (sourceFastSetup S.family S.member)
        (torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm
          (torusFirstStepCharacterModeIndex T η))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [hval]
    rcases (show a.1 = 0 ∨ a.1 = 1 by
      by_cases h : a.1 = 0
      · exact Or.inl h
      · exact Or.inr (Fin.eq_one_of_ne_zero a.1 h)) with h | h
    · rw [h] at ha
      exact add_pos_of_pos_of_nonneg ha (hnon 1)
    · rw [h] at ha
      exact add_pos_of_nonneg_of_pos (hnon 0) ha
  let l := S.order.symm ⟨m, hm⟩
  have hl : l.val < S.discarded := by
    by_contra! h
    let ν : Fin 2 := ⟨l.val - S.discarded, by have := l.isLt; omega⟩
    have he : Fin.natAdd S.discarded ν = l := by
      apply Fin.ext
      simp only [Fin.val_natAdd, ν]
      omega
    apply hSelected ν
    rw [he, show S.order l = ⟨m, hm⟩ from S.order.apply_symm_apply _]
  let i : Fin S.discarded := ⟨l.val, hl⟩
  have hi : Fin.castAdd 2 i = l := Fin.ext rfl
  have hindex : (S.order (Fin.castAdd 2 i)).val = m := by
    rw [hi, show S.order l = ⟨m, hm⟩ from S.order.apply_symm_apply _]
  have hmomentum : S.discardedMomentum i = k := by
    simp only [LastModeMovingCoordinates.discardedMomentum, hindex, m,
      Equiv.symm_apply_apply, k, η]
  have hω : 0 < c (ω i) := by
    rw [← hc, ← hmomentum]
    exact hActive i
  have hdisj : c 0 = 0 ∨ c 1 = 0 := by
    have h := witnessMovingCutoff_chartDisjoint S.family S.member k
    dsimp only at h
    exact h
  have hflavour : ω i = a.1 := by
    rcases hdisj with h₀ | h₁
    · have hone (ν : Fin 2) (hν : 0 < c ν) : ν = 1 :=
        Fin.eq_one_of_ne_zero ν (fun h => hν.ne' (h ▸ h₀))
      exact (hone _ hω).trans (hone _ ha).symm
    · have hzero (ν : Fin 2) (hν : 0 < c ν) : ν = 0 := by
        by_contra h
        exact hν.ne' ((Fin.eq_one_of_ne_zero ν h) ▸ h₁)
      exact (hzero _ hω).trans (hzero _ ha).symm
  refine ⟨i, Prod.ext hflavour ?_⟩
  change ((torusFirstStepCharacterModeIndex T).symm (S.order (Fin.castAdd 2 i)).val)⁻¹ = _
  rw [hindex]
  simp only [m, Equiv.symm_apply_apply, inv_inv]

/-- The matched chart's discarded embedding covers its active nonselected modes. -/
theorem LastModeMovingCoordinates.discardedGridEmbedding_mem_range_of_positive
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (a : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let m := torusFirstStepCharacterModeIndex T (a.2)⁻¹
    (∀ ν, m ≠ (S.order (Fin.natAdd S.discarded ν)).val) →
    0 < adaptedInfraredCutoff M.infrared 0 (finiteVolumeBBFGridMomentum Γ τ a) →
    a ∈ Set.range (S.discardedGridEmbedding ω) := by
  have hcenter (ν : Fin 2) : M.infrared.shell.p ν =
      physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν := by
    rw [hP]
    fin_cases ν
    · exact M.center_eq.1.trans M.plus_eq
    · exact M.center_eq.2.trans M.minus_eq
  have hcut : adaptedInfraredCutoff M.infrared 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member) := by
    rw [hP]
    exact funext (M.outerCutoff_eq_physical_of_profile hχ)
  exact S.discardedGridEmbedding_mem_range_of_positive_of_chart M.infrared ω hcenter hcut hActive a

/-- The shifted-grid covariance restricts to the actual discarded array in
its original order. This applies to the normalized shell multipliers and
the terminal covariance used at the stopping scale (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedGridEmbedding_covariance
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (p : Fin 2 → ℝ × ℝ) (ω : Fin S.discarded → Fin 2)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (g : Fin 2 → (ℝ × ℝ) → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    (finiteVolumeBBFGridCovariance Γ τ grid g).submatrix e e =
      Matrix.diagonal fun i => g (ω i)
        (physicalTorusChartDifference (S.discardedMomentum i) (p (ω i))) := by
  intro Γ τ e
  rw [finiteVolumeBBFGridCovariance, Matrix.submatrix_diagonal _ _
    (grid.symm.injective.comp (S.discardedGridEmbedding ω).injective)]
  congr 1
  funext i
  have he : grid (e i) = S.discardedGridEmbedding ω i := grid.apply_symm_apply _
  change g (grid (e i)).1 (finiteVolumeBBFGridMomentum Γ τ (grid (e i))) = _
  rw [he]
  exact congrArg (g (ω i)) (S.discardedGridEmbedding_momentum p ω i)

/-- The shell covariance of the stopped moving history is the restriction
of the full shifted-grid covariance, including the square of the matched
noise-field scale used by the projected history (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedGridEmbedding_absorbedCovariance
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (j : ℕ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let Z := M.bulk.referenceNormalization
    let z := Z (j + 1) / Z j - 1
    let g ω q := criticalAbsorbedShell M.infrared j (Z j) z false ω q
    (finiteVolumeBBFGridCovariance Γ τ grid
      (fun ω q => M.torusHistory.fieldScale j ^ 2 * g ω q)).submatrix e e =
      M.torusHistory.fieldScale j ^ 2 • Matrix.diagonal (fun i =>
        g (ω i) (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i)))) := by
  intro Γ τ e Z z g
  rw [S.discardedGridEmbedding_covariance M.infrared.shell.p ω grid,
    ← Matrix.diagonal_smul]
  rfl

private theorem lastMode_adaptedCutoff_le_outer
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ) :
    adaptedInfraredCutoff D j q ≤ adaptedInfraredCutoff D 0 q := by
  have hscale : ∀ k, (infraredScale D.shell k)⁻¹ = (2 : ℝ) ^ k / D.shell.dStar.1 := by
    intro k
    rw [infraredScale, inv_div]
  have hn (c : ℝ) (hc : 0 ≤ c) (x : ℝ × ℝ) :
      momentumNorm (c • x) = c * momentumNorm x := by
    unfold momentumNorm
    change Real.sqrt ((c * x.1) ^ 2 + (c * x.2) ^ 2) =
      c * Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
    rw [show (c * x.1) ^ 2 + (c * x.2) ^ 2 =
      c ^ 2 * (x.1 ^ 2 + x.2 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg hc]
  unfold adaptedInfraredCutoff
  apply D.shell.chi_antitone
  simp only [hscale, map_smul]
  rw [hn _ (div_nonneg (pow_nonneg (by norm_num) _) D.shell.dStar.property.le),
    hn _ (div_nonneg (pow_nonneg (by norm_num) _) D.shell.dStar.property.le), pow_zero]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) D.shell.dStar.property.le)
    (momentumNorm_nonneg _)

private noncomputable def lastMode_selectedGrid
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (ν : Fin 2) :
    FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T) :=
  (ν, ((torusFirstStepCharacterModeIndex T).symm
    (S.order (Fin.natAdd S.discarded ν)).val)⁻¹)

/-- The retained grid character of each flavour reads the displacement
from the matched centre of the same physical Fourier mode. This gives the
momentum of the actual terminal chart at both selected fields
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.selectedGridMomentum_eq
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (p : Fin 2 → ℝ × ℝ) (ω : Fin 2)
    (hq : S.q ω = physicalTorusChartDifference
      (S.momentum (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ω)))) (p ω)) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let χ := ((torusFirstStepCharacterModeIndex T).symm
      (S.order (Fin.natAdd S.discarded ω)).val)⁻¹
    finiteVolumeBBFGridMomentum Γ τ (ω, χ) = S.q ω := by
  rw [hq]
  simpa only [LastModeMovingCoordinates.momentum, Equiv.symm_apply_apply] using
    lastMode_shiftedGridMomentum_eq_chartDifference T y p ω
      ((torusFirstStepCharacterModeIndex T).symm (S.order (Fin.natAdd S.discarded ω)).val)

/-- An omitted flavour-grid coordinate either has zero outer cutoff, or is
the selected momentum in its own flavour. The selected cutoff in the other
flavour vanishes by disjointness of the physical charts (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
private theorem lastMode_discardedGrid_complement_of_chart
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (D : AdaptedInfraredCutoffData) (ω : Fin S.discarded → Fin 2)
    (hcenter : ∀ ν, D.shell.p ν =
      physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν)
    (hcut : adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (hActive : ∀ i, 0 < adaptedInfraredCutoff D 0
      (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))))
    (a : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (ha : a ∉ Set.range (S.discardedGridEmbedding ω))
    (hplateau : ∀ ν, adaptedInfraredCutoff D 0
      (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) = 1) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let q := finiteVolumeBBFGridMomentum Γ τ a
    adaptedInfraredCutoff D 0 q = 0 ∨
      a = lastMode_selectedGrid S a.1 ∧
      q = physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded a.1)))) (D.shell.p a.1) := by
  intro Γ τ q
  by_cases hc : adaptedInfraredCutoff D 0 q = 0
  · exact Or.inl hc
  right
  have hqpos : 0 < adaptedInfraredCutoff D 0 q :=
    lt_of_le_of_ne (infraredCutoff_value_bounds _ _).1 (Ne.symm hc)
  let η := a.2⁻¹
  let k := torusFirstStepActualModeMomentum y η
  have hs : ∃ ν, torusFirstStepCharacterModeIndex T η =
      (S.order (Fin.natAdd S.discarded ν)).val := by
    by_contra! hs
    exact ha (S.discardedGridEmbedding_mem_range_of_positive_of_chart D ω hcenter hcut hActive a hs hqpos)
  obtain ⟨ν, hν⟩ := hs
  have hk : S.momentum (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν))) = k := by
    simp only [LastModeMovingCoordinates.momentum, Equiv.symm_apply_apply, ← hν, k]
  have hq : q = physicalTorusChartDifference k (D.shell.p a.1) := by
    simpa only [η, inv_inv, Prod.eta] using
      lastMode_shiftedGridMomentum_eq_chartDifference T y D.shell.p a.1 η
  let c (μ : Fin 2) := physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member)
    (physicalTorusChartDifference k (physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) μ))
  have hc' (μ : Fin 2) : adaptedInfraredCutoff D 0
      (physicalTorusChartDifference k (D.shell.p μ)) = c μ := by
    rw [hcut, hcenter]
  have hleft : c a.1 ≠ 0 := by rwa [hq, hc'] at hc
  have hright : c ν = 1 := by
    have h := hplateau ν
    rwa [hk, hc'] at h
  have hright' : c ν ≠ 0 := by rw [hright]; exact one_ne_zero
  have hdisj : c 0 = 0 ∨ c 1 = 0 := by
    have h := witnessMovingCutoff_chartDisjoint S.family S.member k
    dsimp only at h
    exact h
  have he : a.1 = ν := by
    rcases hdisj with hz | hz
    · exact (Fin.eq_one_of_ne_zero a.1 (fun h => hleft (h ▸ hz))).trans
        (Fin.eq_one_of_ne_zero ν (fun h => hright' (h ▸ hz))).symm
    · have hzero (μ : Fin 2) (hn : c μ ≠ 0) : μ = 0 := by
        by_contra h
        exact hn (Fin.eq_one_of_ne_zero μ h ▸ hz)
      exact (hzero _ hleft).trans (hzero _ hright').symm
  refine ⟨Prod.ext rfl ?_, by rw [hq, he, hk]⟩
  change a.2 = ((torusFirstStepCharacterModeIndex T).symm
    (S.order (Fin.natAdd S.discarded a.1)).val)⁻¹
  rw [he, ← hν, Equiv.symm_apply_apply]
  exact (inv_inv a.2).symm

private theorem lastMode_discardedGrid_complement
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (a : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (ha : a ∉ Set.range (S.discardedGridEmbedding ω))
    (hplateau : ∀ ν, adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) = 1) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let q := finiteVolumeBBFGridMomentum Γ τ a
    adaptedInfraredCutoff M.infrared 0 q = 0 ∨
      a = lastMode_selectedGrid S a.1 ∧
      q = physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded a.1)))) (M.infrared.shell.p a.1) := by
  have hcenter (ν : Fin 2) : M.infrared.shell.p ν =
      physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν := by
    rw [hP]
    fin_cases ν
    · exact M.center_eq.1.trans M.plus_eq
    · exact M.center_eq.2.trans M.minus_eq
  have hcut : adaptedInfraredCutoff M.infrared 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member) := by
    rw [hP]
    exact funext (M.outerCutoff_eq_physical_of_profile hχ)
  exact lastMode_discardedGrid_complement_of_chart S M.infrared ω hcenter hcut hActive a ha hplateau

/-- The bare and absorbed annuli have no noise at an omitted grid
coordinate before stopping (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; §5.4.2 [`sec:critical-flow`]). -/
theorem LastModeMovingCoordinates.shellCutoff_eq_zero_off_discardedGrid
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    {last : ℕ} (hplateau : ∀ j ≤ last, ∀ ν, adaptedInfraredCutoff M.infrared j
      (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) = 1)
    (a : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (ha : a ∉ Set.range (S.discardedGridEmbedding ω)) (j : ℕ) (hj : j < last) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    adaptedInfraredShellCutoff M.infrared j (finiteVolumeBBFGridMomentum Γ τ a) = 0 := by
  intro Γ τ
  let q := finiteVolumeBBFGridMomentum Γ τ a
  change adaptedInfraredShellCutoff M.infrared j q = 0
  rcases lastMode_discardedGrid_complement S M ω hP hχ hActive a ha
      (hplateau 0 (Nat.zero_le _)) with h | h
  · have hf (k : ℕ) : adaptedInfraredCutoff M.infrared k q = 0 :=
      le_antisymm ((lastMode_adaptedCutoff_le_outer _ k q).trans_eq h)
        (infraredCutoff_value_bounds _ _).1
    simp only [adaptedInfraredShellCutoff, hf, sub_zero]
  · have hq : q = _ := h.2
    rw [adaptedInfraredShellCutoff, hq, hplateau j hj.le, hplateau (j + 1) hj, sub_self]

/-- Before the stopping scale the actual absorbed shell has zero covariance
on every grid coordinate outside the discarded image. At a selected mode the
two successive cutoffs are both one, so the shell numerator vanishes even
when the dispersion vanishes (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.absorbedShell_eq_zero_off_discardedGrid
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (hplateau : ∀ j ≤ S.J, ∀ ν, adaptedInfraredCutoff M.infrared j
      (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) = 1)
    (a : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (ha : a ∉ Set.range (S.discardedGridEmbedding ω)) (j : ℕ) (hj : j < S.J) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let Z := M.bulk.referenceNormalization
    criticalAbsorbedShell M.infrared j (Z j) (Z (j + 1) / Z j - 1) false
      a.1 (finiteVolumeBBFGridMomentum Γ τ a) = 0 := by
  intro Γ τ Z
  let q := finiteVolumeBBFGridMomentum Γ τ a
  have hz := S.shellCutoff_eq_zero_off_discardedGrid M ω hP hχ hActive hplateau a ha j hj
  change adaptedInfraredShellCutoff M.infrared j q = 0 at hz
  change criticalAbsorbedShell M.infrared j (Z j) (Z (j + 1) / Z j - 1) false a.1 q = 0
  simp only [criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, hz,
    Complex.ofReal_zero, zero_div, mul_zero]

/-- Every integrated covariance of the sequence, including its bare
matching step, is supported on the discarded array. Here `last` counts
the bare matching step and all following absorbed shells. -/
theorem LastModeMovingCoordinates.causalShell_eq_zero_off_discardedGrid
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    {last : ℕ} (hplateau : ∀ j ≤ last, ∀ ν, adaptedInfraredCutoff M.infrared j
      (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) = 1)
    (a : FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (ha : a ∉ Set.range (S.discardedGridEmbedding ω)) (j : ℕ) (hj : j < last) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let P := M.infrared
    let Z := M.bulk.referenceNormalization
    let z j := if j = 0 then 0 else Z j / Z (j - 1) - 1
    criticalCausalShells (criticalHalfCutoff P)
      (criticalMatchingShell (criticalHalfCutoff P) (adaptedInfraredCutoff P 0) false)
      z Z false j a.1 (finiteVolumeBBFGridMomentum Γ τ a) = 0 := by
  intro Γ τ P Z z
  let q := finiteVolumeBBFGridMomentum Γ τ a
  have hz := S.shellCutoff_eq_zero_off_discardedGrid M ω hP hχ hActive hplateau a ha j hj
  change adaptedInfraredShellCutoff P j q = 0 at hz
  change criticalCausalShells (criticalHalfCutoff P)
    (criticalMatchingShell (criticalHalfCutoff P) (adaptedInfraredCutoff P 0) false)
    z Z false j a.1 q = 0
  cases j with
  | zero =>
    rw [criticalCausalShells, criticalMatchingShell_halfCutoff, hz, Complex.ofReal_zero, zero_div]
  | succ j =>
    rw [criticalCausalShells, criticalAbsorbedShell_halfCutoff]
    simp only [criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, hz,
      Complex.ofReal_zero, zero_div, mul_zero]

/-- Sum a shell integrand over the actual discarded modes by summing it on
the full shifted grid and removing both selected modes. The condition on
the integrand holds for the quadratic log and for its smooth and residual
parts, since they vanish when the shell's adapted cutoff is zero
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.sum_grid_eq_discarded_add_selected_of_chart
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (D : AdaptedInfraredCutoffData) (ω : Fin S.discarded → Fin 2)
    (hcenter : ∀ ν, D.shell.p ν =
      physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν)
    (hcut : adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (hActive : ∀ i, 0 < adaptedInfraredCutoff D 0
      (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))))
    (hplateau : ∀ ν, adaptedInfraredCutoff D 0
      (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) = 1)
    (j : ℕ) (f : Fin 2 → (ℝ × ℝ) → ℂ)
    (hf : ∀ ν q, adaptedInfraredCutoff D j q = 0 → f ν q = 0) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    (∑ a : FiniteVolumeBBFGrid Γ, f a.1 (finiteVolumeBBFGridMomentum Γ τ a)) =
      (∑ i, f (ω i) (physicalTorusChartDifference (S.discardedMomentum i)
        (D.shell.p (ω i)))) +
      ∑ ν, f ν (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) := by
  classical
  intro Γ τ
  let e := S.discardedGridEmbedding ω
  let s := lastMode_selectedGrid S
  let E := Finset.univ.image e
  let A := Finset.univ.image s
  let g (a : FiniteVolumeBBFGrid Γ) := f a.1 (finiteVolumeBBFGridMomentum Γ τ a)
  have hs : Function.Injective s := fun _ _ h => congrArg Prod.fst h
  have hdisj : Disjoint E A := by
    apply Finset.disjoint_left.mpr
    intro a haE haA
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp haE
    obtain ⟨ν, _, hν⟩ := Finset.mem_image.mp haA
    have hchar := congrArg (fun a : FiniteVolumeBBFGrid Γ => a.2⁻¹) (hi.trans hν.symm)
    change (((torusFirstStepCharacterModeIndex T).symm
      (S.order (Fin.castAdd 2 i)).val)⁻¹)⁻¹ =
      (((torusFirstStepCharacterModeIndex T).symm
      (S.order (Fin.natAdd S.discarded ν)).val)⁻¹)⁻¹ at hchar
    simp only [inv_inv] at hchar
    have hindex := S.order.injective
      (Subtype.ext ((torusFirstStepCharacterModeIndex T).symm.injective hchar))
    have hval := congrArg Fin.val hindex
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  have hz (a : FiniteVolumeBBFGrid Γ) (ha : a ∉ E ∪ A) : g a = 0 := by
    have he : a ∉ Set.range e := by
      rintro ⟨i, rfl⟩
      exact ha (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    rcases lastMode_discardedGrid_complement_of_chart S D ω hcenter hcut hActive a he hplateau with h | h
    · exact hf _ _ (le_antisymm ((lastMode_adaptedCutoff_le_outer _ j _).trans_eq h)
        (infraredCutoff_value_bounds _ _).1)
    · exact (ha (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨a.1, Finset.mem_univ _, h.1.symm⟩))).elim
  change ∑ a, g a = _
  rw [← Finset.sum_subset (Finset.subset_univ (E ∪ A)) (fun a _ ha => hz a ha),
    Finset.sum_union hdisj]
  dsimp only [E, A]
  rw [Finset.sum_image e.injective.injOn, Finset.sum_image hs.injOn]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg (f (ω i)) (S.discardedGridEmbedding_momentum D.shell.p ω i)
  · apply Finset.sum_congr rfl
    intro ν _
    change f ν (finiteVolumeBBFGridMomentum Γ τ
      (ν, ((torusFirstStepCharacterModeIndex T).symm
        (S.order (Fin.natAdd S.discarded ν)).val)⁻¹)) = _
    simpa only [LastModeMovingCoordinates.momentum, Equiv.symm_apply_apply] using
      congrArg (f ν) (lastMode_shiftedGridMomentum_eq_chartDifference T y D.shell.p ν
        ((torusFirstStepCharacterModeIndex T).symm (S.order (Fin.natAdd S.discarded ν)).val))

/-- Shifted grid sum specialized to the matched chart. -/
theorem LastModeMovingCoordinates.sum_grid_eq_discarded_add_selected
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (hplateau : ∀ ν, adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) = 1)
    (j : ℕ) (f : Fin 2 → (ℝ × ℝ) → ℂ)
    (hf : ∀ ν q, adaptedInfraredCutoff M.infrared j q = 0 → f ν q = 0) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    (∑ a : FiniteVolumeBBFGrid Γ, f a.1 (finiteVolumeBBFGridMomentum Γ τ a)) =
      (∑ i, f (ω i) (physicalTorusChartDifference (S.discardedMomentum i)
        (M.infrared.shell.p (ω i)))) +
      ∑ ν, f ν (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) := by
  have hcenter (ν : Fin 2) : M.infrared.shell.p ν =
      physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν := by
    rw [hP]
    fin_cases ν
    · exact M.center_eq.1.trans M.plus_eq
    · exact M.center_eq.2.trans M.minus_eq
  have hcut : adaptedInfraredCutoff M.infrared 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member) := by
    rw [hP]
    exact funext (M.outerCutoff_eq_physical_of_profile hχ)
  exact S.sum_grid_eq_discarded_add_selected_of_chart M.infrared ω hcenter hcut hActive hplateau j f hf

end TiltedIsing.Impl.Transfer

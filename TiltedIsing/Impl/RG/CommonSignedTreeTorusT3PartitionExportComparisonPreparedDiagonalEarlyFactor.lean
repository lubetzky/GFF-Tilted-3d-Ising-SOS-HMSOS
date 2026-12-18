-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeDefect
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonTerminal
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGrowth

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 Packet8NativeTrajectoryAt
open scoped Topology ENNReal NNReal

local instance comparisonUniformDiagonalOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Apply the diagonal winding comparison to the selected grid, using
the running word budget to produce the complete-degree vacuum caps. -/
private theorem s8Stopped_twoSlotDiag_defect_le_of_runningBudget_afterFactor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {H s₀ K I lo Cp : ℝ} (hH : 1 ≤ H) (hs₀ : 0 < s₀) (hK : 0 < K)
    (hI : 1 ≤ I) (hlo : 0 < lo) (hCp : 0 < Cp)
    (C : JetFlowConstants) (hCost : lastMode_physicalShellGramCost H I lo C.c₁ C.cΓ ≤ C.cΓ) :
    ∃ L₀ c factor : ℝ, 0 < L₀ ∧ 0 < c ∧ 0 < factor ∧
    ∀ {R B : ℝ}, 0 < R → 0 ≤ B → 2 * (Cp / C.cΓ) * (s₀ * B) ≤ 1 / 4 →
    let M := (10 + 12 * L₀) * (s₀ * B)
    ∀ {β : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates) (j : ℕ),
    let T := p.toNativeTrajectory hm critical
    let s := infraredScale T.native.shell j
    let b k := (7 / 6 : ℝ) ^ k * B
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let Λ := C.c₁ / C.cΓ
    let u := (V.normAt C.κ C.ρ s).toReal
    T.IsMatched → rgTorusShapeNorm p.T ≤ H → ‖jetAdaptedMomentumInverse T.native‖ ≤ I →
    lo ≤ (p.T.scale : ℝ) * s → T.native.shell.dStar.val ≤ s₀ →
    V.FiniteAt C.κ C.ρ s →
    Nonempty (JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) C.κ s C.c₁ C.cΓ) →
    ∀ (radius : Finset CoefficientRgEdge → ℝ≥0), (∀ E, 0 < radius E) →
      (∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R / 2) →
    (∀ k, (∀ E n α x, ∃ q, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun Y => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField (F := E) k Y n α x) q 0 (radius E)) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow k C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow k C.κ C.ρ e z) * R ^ m ≤ b k) →
    SourceRGShellBounds T.native j K C.c₁ C.cΓ (T.shells j) →
    (∀ (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K s z ≤ Cp * s ^ (1 + (l.2.order + m.2.order))) →
    (∀ l m : JetLeg × (ℤ × ℤ), ‖(sourceRGPairing T.native T.shells j).value l m‖ *
      jetKernelOneStepLineWeight C.κ s (l.2 - m.2) ≤ Cp * s ^ (1 + (l.1.2.order + m.1.2.order))) →
    ∀ (σ : ℝ≥0), 0 < σ → firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤ →
    Λ * u ≤ 1 / 4 → Λ * (u + (s * ((Cp / C.cΓ) * factor) / Λ) * b j) ≤ 1 / 2 →
    ∀ (E : Finset CoefficientRgEdge), nativeWindingThreshold H E ≤ p.T.scale →
    ∀ (rad : ℝ≥0), 0 < rad → rad ≤ radius E →
      4 * max 1 (Cp / C.cΓ) * max 1 (4 * (s * b j)) * R⁻¹ * (E.card : ℝ) * rad < 1 →
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < rad →
      ‖T.twoSlotDiag p.G j X - T.shellSource j X‖ ≤
        M * dyadicSourceTerm (1 / 2) c ((p.T.scale : ℝ) * T.native.shell.dStar.val) j) ∧
    ∀ X : CoefficientRgFiniteSource E, ‖X‖ < rad →
      AnalyticAt ℂ (fun Y => T.twoSlotDiag p.G j Y - T.shellSource j Y) X := by
  classical
  obtain ⟨L₀, c₀, cd, factor, hL₀, hc₀, hcd, hfactor, hDefect⟩ :=
    twoSlotDiag_defect_le (F := F) hH hs₀ hK C.c₁_pos hI hlo C hCost
  refine ⟨L₀, min cd c₀, factor, hL₀, lt_min hcd hc₀, hfactor, ?_⟩
  intro R B hR hB hCap M β Nseed p hm critical j T s b V Λ u hMatch hShape hInv hStop hScale hV ⟨hTree⟩
    radius hRad hPack hRunning hShell hShellPoint hPoint σ hσ hMarked hOrd hSmall E hN rad hr hrle hrad
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hκ := C.κ_pos.le
  have hg := C.cΓ_pos
  have hDeg : 20 * Real.sqrt C.cΓ ≤ C.ρ := by
    have ht : 5 * Real.sqrt C.cΓ / C.ρ ≤ 1 / 4 := by
      simpa only [mul_div_assoc, ← mul_assoc, show (4 : ℝ) * (5 / 4) = 5 by norm_num]
        using C.windingGramReserve
    linarith [(div_le_iff₀ hρ).mp ht]
  obtain ⟨hBnn, hFix, hBound, hDegree⟩ :=
    T.nativeVacuumDegreeCaps_of_wordBudget j hρ hg.le hR (by dsimp [b]; positivity) hDeg (hRunning j).2
  have hCpΓ : 0 ≤ Cp / C.cΓ := div_nonneg hCp.le hg.le
  have hScaleB : T.native.shell.dStar.val * B ≤ s₀ * B := mul_le_mul_of_nonneg_right hScale hB
  have hCap' : 2 * (Cp / C.cΓ) * (T.native.shell.dStar.val * B) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hScaleB (by positivity)).trans hCap
  obtain ⟨hDamp, hMarkSmall⟩ :=
    nativeVacuumMark_damped_sevenSixths T.native.shell j hB hCpΓ hCap'
  have hMass : 0 ≤ s * b j := by
    exact mul_nonneg (div_pos T.native.shell.dStar.property (by positivity)).le
      (mul_nonneg (pow_nonneg (by norm_num) _) hB)
  have hGramDegree : (4 * (5 / 4 : ℝ)) * Real.sqrt C.cΓ ≤ C.ρ := by
    linarith [Real.sqrt_nonneg C.cΓ]
  have hGuard : s ≤ s₀ := (infraredScale_le_dStar T.native.shell j).trans hScale
  obtain ⟨hPointwise, hAnalytic⟩ := hDefect T hMatch p.T hShape p.G j hInv hStop hGuard hκ hρ hV
    hR radius hRad hPack b hRunning hV hCp hShell hShellPoint σ hσ hMarked
    hκ hρ hCp.le hTree hPoint hV _ hBnn _ hGramDegree hMass (inv_nonneg.mpr hR.le)
    hOrd hMarkSmall hDegree hBound
    (T.runningSourceInput_analyticAt_of_series j radius (hRunning j).1) hFix hSmall E hN
    (Fintype.equivFin (FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice p.T))).symm
    rad hr hrle hrad
  refine ⟨fun X hX => (hPointwise X hX).trans ?_, hAnalytic⟩
  have hDamp' : s * b j ≤ (s₀ * B) * dyadicWeight (3 / 4) j :=
    hDamp.trans (mul_le_mul_of_nonneg_right hScaleB (by unfold dyadicWeight; positivity))
  let gap := 1 - (2 * R⁻¹) * (E.card : ℝ) * (rad : ℝ)
  have hPack' : 4 * R⁻¹ * (E.card : ℝ) * (rad : ℝ) < 1 := by
    refine lt_of_le_of_lt ?_ hrad
    have h₁ : (4 : ℝ) ≤ 4 * max 1 (Cp / C.cΓ) := le_mul_of_one_le_right (by norm_num) (le_max_left _ _)
    have h₂ : 4 * max 1 (Cp / C.cΓ) ≤ 4 * max 1 (Cp / C.cΓ) * max 1 (4 * (s * b j)) :=
      le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h₁.trans h₂) (inv_nonneg.mpr hR.le)) (Nat.cast_nonneg _)) rad.coe_nonneg
  have hgap : 1 / 2 ≤ gap := by dsimp [gap]; linarith
  have hNum : 5 * (s₀ * B) / gap ≤ 10 * (s₀ * B) := by
    apply (div_le_iff₀ (by linarith : 0 < gap)).mpr
    nlinarith [mul_nonneg (show 0 ≤ s₀ * B by positivity) (show 0 ≤ gap - 1 / 2 by linarith)]
  refine (nativeDefectBound_le_dyadic j (by linarith : 0 < gap) hL₀.le
    (show 0 ≤ s₀ * B by positivity) hDamp' hDamp').trans ?_
  have heq : dyadicScale j * ((p.T.scale : ℝ) * T.native.shell.dStar.val) =
      (p.T.scale : ℝ) * s := by
    simp only [dyadicScale_eq_rpow, s, infraredScale, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast, div_eq_mul_inv]
    ring
  have hExp : -(1 / 2 * (j : ℝ)) = -(j : ℝ) / 2 := by ring
  rw [dyadicSourceTerm, dyadicWeight_eq_rpow, heq, hExp]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ 10 * (s₀ * B) + 12 * L₀ * (s₀ * B) := add_le_add hNum le_rfl
    _ = _ := by ring

/-- Evaluate the diagonal winding estimate on the comparison grid using the
selected positive marked radius and the terminal floor. The regular source
disc is shrunk before the receiving point, uniformly over the prefix. -/
private theorem s8Stopped_comparisonDiagonal_of_runningBudget_afterFactor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {K I lo Cp : ℝ} (hH : 1 ≤ S.H.val) (hK : 0 < K) (hI : 1 ≤ I)
    (hlo : 0 < lo) (hCp : 0 < Cp)
    (C : JetFlowConstants) (hCost : lastMode_physicalShellGramCost S.H.val I lo C.c₁ C.cΓ ≤ C.cΓ)
    (hNarrow : C.κ ≤ K) (hMarked : S8SelectedPositiveMarkedRadius S) :
    ∃ L₀ c factor : ℝ, 0 < L₀ ∧ 0 < c ∧ 0 < factor ∧
    ∀ {R B : ℝ}, 0 < R → 0 ≤ B → 2 * (Cp / C.cΓ) * (S.s.val / 2 * B) ≤ 1 / 4 →
    ∀ (radius : Finset CoefficientRgEdge → ℝ≥0), (∀ E, 0 < radius E) →
    (∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R / 2) →
    let M := (10 + 12 * L₀) * (S.s.val / 2 * B)
    ∃ r : Finset CoefficientRgEdge → ℝ≥0, (∀ E, 0 < r E ∧ r E ≤ radius E) ∧
    ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates),
    let T := p.toNativeTrajectory hm critical
    let A := movingNativeChart (S.P.O p.i p.y)
    let u := PhysicalT2BulkHistory.state A T.compensated
    let s := infraredScale T.native.shell
    let V j := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let Λ := C.c₁ / C.cΓ
    T.IsMatched → ‖jetAdaptedMomentumInverse T.native‖ ≤ I →
    ∀ (selected : Fin 2 → Fin p.G.modes), PhysicalT3TerminalGeometry p.G A u selected p.frame.J lo (2 * lo) →
    (∀ k, (∀ E n α x, ∃ q, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun Y => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField (F := E) k Y n α x) q 0 (radius E)) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow k C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow k C.κ C.ρ e z) * R ^ m ≤ (7 / 6 : ℝ) ^ k * B) →
    ∀ j < p.frame.J, (V j).FiniteAt C.κ C.ρ (s j) →
    SourceRGShellBounds T.native j K C.c₁ C.cΓ (T.shells j) →
    (∀ (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K (s j) z ≤ Cp * (s j) ^ (1 + (l.2.order + m.2.order))) →
    Λ * ((V j).normAt C.κ C.ρ (s j)).toReal ≤ 1 / 4 →
    Λ * ((V j).normAt C.κ C.ρ (s j)).toReal + (Cp / C.cΓ) * factor * (S.s.val / 2 * B) ≤ 1 / 2 →
    ∀ E : Finset CoefficientRgEdge, nativeWindingThreshold S.H.val E ≤ p.T.scale →
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < r E →
      ‖T.twoSlotDiag p.G j X - T.shellSource j X‖ ≤
        M * dyadicSourceTerm (1 / 2) c ((p.T.scale : ℝ) * A.shell.dStar.val) j) ∧
    ∀ X : CoefficientRgFiniteSource E, ‖X‖ < r E →
      AnalyticAt ℂ (fun Y => T.twoSlotDiag p.G j Y - T.shellSource j Y) X := by
  obtain ⟨σ, budget, hσ, hBudget, hFinite⟩ := hMarked
  have hs₀ : 0 < S.s.val / 2 := half_pos S.s.property
  obtain ⟨L₀, c, factor, hL₀, hc, hFactor, hDiag⟩ :=
    s8Stopped_twoSlotDiag_defect_le_of_runningBudget_afterFactor (S := S) hH hs₀ hK hI hlo hCp C hCost
  refine ⟨L₀, c, factor, hL₀, hc, hFactor, ?_⟩
  intro R B hR hB hCap radius hRadius hPack M
  let L := 4 * max 1 (Cp / C.cΓ) * max 1 (4 * (S.s.val / 2 * B)) * R⁻¹
  have hL : 0 < L := by positivity
  let cut (E : Finset CoefficientRgEdge) := 1 / (2 * L * ((E.card : ℝ) + 1))
  have hCut E : 0 < cut E := by dsimp only [cut]; positivity
  let r E := min (radius E) (⟨cut E, (hCut E).le⟩ : ℝ≥0)
  refine ⟨r,
    fun E => ⟨lt_min (hRadius E) (by exact_mod_cast hCut E), min_le_left ..⟩, hFinite.mono ?_⟩
  intro β hAt Nseed p hm critical T A u s V Λ hMatch hInv selected hGeo hRunning j hj
    hV hShell hPoint hOrd hSmall E hN
  have hScale : T.native.shell.dStar.val = S.s.val / 2 := T.native_shell_dStar
  have hFloor : lo ≤ (p.T.scale : ℝ) * s j :=
    (p.shellFloors_of_terminalGeometry selected u hGeo).1 j hj.le
  have hPair := (lastMode_sourceShellBounds_weakenWeight C.κ_pos.le hNarrow hShell).1.2
  have hPoint' (l m : JetLeg × (ℤ × ℤ)) :
      ‖(sourceRGPairing T.native T.shells j).value l m‖ *
        jetKernelOneStepLineWeight C.κ (s j) (l.2 - m.2) ≤
          Cp * (s j) ^ (1 + (l.1.2.order + m.1.2.order)) := by
    change ‖(sourceRGShellPairing T.native (T.shells j)).value l m‖ * _ ≤ _
    have hTranslate : (sourceRGShellPairing T.native (T.shells j)).value
        (l.1, l.2 - m.2) (m.1, 0) =
        (sourceRGShellPairing T.native (T.shells j)).value l m := by
      simpa only [sub_eq_add_neg, add_neg_cancel] using
        (sourceRGShellPairing T.native (T.shells j)).translate (-m.2) l m
    rw [← hTranslate]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hPoint l.1 m.1 (l.2 - m.2))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hNarrow (Real.sqrt_nonneg _))
  have hCγ : 0 ≤ Cp / C.cΓ := div_nonneg hCp.le C.cΓ_pos.le
  have hDamped := (nativeVacuumMark_damped_sevenSixths T.native.shell j hB hCγ
    (by rwa [hScale])).1
  have hMass : s j * ((7 / 6 : ℝ) ^ j * B) ≤ S.s.val / 2 * B := by
    rw [hScale] at hDamped
    exact hDamped.trans (mul_le_mul_of_nonneg_left (dyadicWeight_three_quarters_le_one j)
      (mul_nonneg hs₀.le hB) |>.trans_eq (mul_one _))
  have hMarkedAt : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤ :=
    (hAt p).trans_lt hBudget
  have hΛ : 0 < Λ := div_pos C.c₁_pos C.cΓ_pos
  have hArity : Λ * (((V j).normAt C.κ C.ρ (s j)).toReal +
      (s j * ((Cp / C.cΓ) * factor) / Λ) * ((7 / 6 : ℝ) ^ j * B)) ≤ 1 / 2 := by
    calc
      _ = Λ * ((V j).normAt C.κ C.ρ (s j)).toReal +
          (Cp / C.cΓ) * factor * (s j * ((7 / 6 : ℝ) ^ j * B)) := by field_simp
      _ ≤ _ := (add_le_add le_rfl (mul_le_mul_of_nonneg_left hMass
        (mul_nonneg hCγ hFactor.le))).trans hSmall
  have hr : 0 < r E := lt_min (hRadius E) (by exact_mod_cast hCut E)
  have hr' : (r E : ℝ) ≤ cut E := by exact_mod_cast (min_le_right (radius E) (⟨cut E, (hCut E).le⟩ : ℝ≥0))
  have hRadiusSmall : 4 * max 1 (Cp / C.cΓ) * max 1 (4 * (s j * ((7 / 6 : ℝ) ^ j * B))) *
      R⁻¹ * (E.card : ℝ) * (r E : ℝ) < 1 := by
    have hCard : (E.card : ℝ) ≤ (E.card : ℝ) + 1 := by linarith
    have hConst : 4 * max 1 (Cp / C.cΓ) * max 1 (4 * (s j * ((7 / 6 : ℝ) ^ j * B))) * R⁻¹ ≤ L :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (max_le_max_left _ (mul_le_mul_of_nonneg_left hMass (by norm_num)))
          (by positivity)) (inv_nonneg.mpr hR.le)
    calc
      _ ≤ L * ((E.card : ℝ) + 1) * cut E := by gcongr
      _ = 1 / 2 := by dsimp only [cut]; field_simp
      _ < 1 := by norm_num
  exact hDiag hR hB hCap p hm critical j hMatch p.shape hInv hFloor hScale.le hV hPair radius hRadius hPack
    hRunning hShell hPoint hPoint' σ hσ hMarkedAt hOrd hArity E hN (r E) hr (min_le_left ..) hRadiusSmall

/-- The prepared ordinary mass supplies the pointwise arity reserve for the
diagonal winding estimate on the same sampled chart. Fix the factor
before choosing the source word mass and radius. -/
theorem s8Stopped_comparisonDiagonal_of_preparedOrdinary_afterFactor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {K I lo Cp cPlanar : ℝ} (hH : 1 ≤ S.H.val) (hK : 0 < K) (hI : 1 ≤ I)
    (hlo : 0 < lo) (hCp : 0 < Cp)
    (C : JetFlowConstants) (hCost : lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar ≤ C.cΓ)
    (hNarrow : C.κ ≤ K) (hMarked : S8SelectedPositiveMarkedRadius S) :
    ∃ L₀ c factor : ℝ, 0 < L₀ ∧ 0 < c ∧ 0 < factor ∧
    ∀ {R B ordinaryMass : ℝ}, 0 < R → 0 ≤ B →
    0 ≤ ordinaryMass → C.c₁ / C.cΓ * ordinaryMass ≤ 1 / 4 →
    2 * (Cp / C.cΓ) * (S.s.val / 2 * B) ≤ 1 / 4 →
    C.c₁ / C.cΓ * ordinaryMass + (Cp / C.cΓ) * factor * (S.s.val / 2 * B) ≤ 1 / 2 →
    ∀ (radius : Finset CoefficientRgEdge → ℝ≥0), (∀ E, 0 < radius E) →
    (∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R / 2) →
    let M := (10 + 12 * L₀) * (S.s.val / 2 * B)
    ∃ r : Finset CoefficientRgEdge → ℝ≥0, (∀ E, 0 < r E ∧ r E ≤ radius E) ∧
    ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates),
    let T := p.toNativeTrajectory hm critical
    let A := movingNativeChart (S.P.O p.i p.y)
    let u := PhysicalT2BulkHistory.state A T.compensated
    let s := infraredScale T.native.shell
    let V j := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    T.IsMatched → ‖jetAdaptedMomentumInverse T.native‖ ≤ I →
    ∀ (selected : Fin 2 → Fin p.G.modes), PhysicalT3TerminalGeometry p.G A u selected p.frame.J lo (2 * lo) →
    (∀ k, (∀ E n α x, ∃ q, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun Y => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField (F := E) k Y n α x) q 0 (radius E)) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow k C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow k C.κ C.ρ e z) * R ^ m ≤ (7 / 6 : ℝ) ^ k * B) →
    (∀ j, (V j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal ordinaryMass) →
    ∀ j < p.frame.J,
    SourceRGShellBounds T.native j K C.c₁ cPlanar (T.shells j) →
    (∀ (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K (s j) z ≤ Cp * (s j) ^ (1 + (l.2.order + m.2.order))) →
    ∀ E : Finset CoefficientRgEdge, nativeWindingThreshold S.H.val E ≤ p.T.scale →
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < r E →
      ‖T.twoSlotDiag p.G j X - T.shellSource j X‖ ≤
        M * dyadicSourceTerm (1 / 2) c ((p.T.scale : ℝ) * A.shell.dStar.val) j) ∧
    ∀ X : CoefficientRgFiniteSource E, ‖X‖ < r E →
      AnalyticAt ℂ (fun Y => T.twoSlotDiag p.G j Y - T.shellSource j Y) X := by
  have hCost' : lastMode_physicalShellGramCost S.H.val I lo C.c₁ C.cΓ ≤ C.cΓ := by
    unfold lastMode_physicalShellGramCost at hCost ⊢
    exact max_le le_rfl ((le_max_right ..).trans hCost)
  have hGram : cPlanar ≤ C.cΓ :=
    (show cPlanar ≤ lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar from le_max_left ..).trans hCost
  obtain ⟨L₀, c, factor, hL₀, hc, hFactor, hDiag⟩ :=
    s8Stopped_comparisonDiagonal_of_runningBudget_afterFactor hH hK hI hlo hCp C hCost'
      hNarrow hMarked
  refine ⟨L₀, c, factor, hL₀, hc, hFactor, ?_⟩
  intro R B ordinaryMass hR hB hOrdNonneg hOrdinary hCap hCombined radius hRadius hPack M
  obtain ⟨r, hr, hDiag⟩ := hDiag hR hB hCap radius hRadius hPack
  refine ⟨r, hr, hDiag.mono ?_⟩
  intro β hAt Nseed p hm critical T A u s V hMatch hInv selected hGeo hRunning hMass
    j hj hShell hPoint E hSize
  have hFinite : (V j).FiniteAt C.κ C.ρ (s j) := (hMass j).trans_lt ENNReal.ofReal_lt_top
  have hOrd := mul_le_mul_of_nonneg_left
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMass j)).trans_eq (ENNReal.toReal_ofReal hOrdNonneg))
    (div_nonneg C.c₁_pos.le C.cΓ_pos.le)
  exact hAt p hm critical hMatch hInv selected hGeo hRunning j hj hFinite (hShell.gram_mono hGram)
    hPoint (hOrd.trans hOrdinary) ((add_le_add hOrd le_rfl).trans hCombined) E hSize

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGramReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeWindingCoefficient
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeDegreeTail
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridCauchy
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeIncrementAnalytic
import Mathlib.Tactic

/-! # The diagonal defect of the native two-slot readout at every shell `j` (also `j = 0`)

`twoSlotDiag_defect_le`: on a matched native trajectory, for `‖X‖ < rad`,
`‖Φ_j X − T.shellSource j X‖` (`Φ_j = T.twoSlotDiag G j`; for `j ≥ 1` it is `H j − H (j+1)`)
is at most
the omitted-degree tail plus the two summed winding readouts:
`(5/4)·(4 Cmark / gap)·e^{−cd √(N s_j)} + 2·(L₀ e^{−c₀ √(N s_j)} s_j)·(6 b_j)`.

Proof. The diagonal value is `∑' r (retained r + principal r + long r)`
(`twoSlotDiag_eq_retained_add_winding_of_calculusConstants`); the bulk value
`T.shellSource j X` is the series of the complete running vacuum orders
(`sourceRGRunningVacuum_hasSum_of_summable`, absolute summability from the degree tail at
cutoff `0`); the omitted complete degrees are bounded by `nativeVacuumDegreeWinding_le` at the
cutoff `2 · G.modes`; the winding readouts by `nativeWindingCoefficient_le` and
`nativeWindingRead_prefix_le` (canonical `vacuumWindingPrefixesAt_of_commonLift`). The analytic
mass of the assembly is supplied from the same `(5/4)`-boosted caps as the degree tail (`damp = 1`).

The constants `L₀, c₀, cd, factor` are chosen from `Hs, s₀, K, c₁, I, lo, C` only, before the
trajectory, the torus, the shell and the source set.

`twoSlotDiag_defect_le_dyadic`: with the damping `Cmark ≤ D·2^{−3j/4}`, `s_j b_j ≤ D·2^{−3j/4}`
(`nativeVacuumMark_damped_sevenSixths`, `nativeVacuum_scale_mul_growth_le`) the bound is
`M · 2^{−j/2} e^{−c √(N s_j)}` with `M = 5D/gap + 12 L₀ D`, `c = min cd c₀`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Transfer Dimers Lozenge Grassmann Packet3
open scoped Classical NNReal ENNReal

variable {F : Weak51.Family}

/-- The bulk endpoint of the two-slot hybrid is the shell source. -/
theorem twoSlotHybrid_succ_eq {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes) (j : ℕ)
    (X : CoefficientRgFiniteSource E) :
    T.twoSlotHybrid G UV j j (j + 1) X = T.shellSource j X := by
  unfold twoSlotHybrid physicalT3NativeHybridTwoSlot
  exact physicalT3NativeHybridOf_bulk _ _ _ _ _ _ _ _

/-- **Diagonal defect of the native two-slot hybrid**, with the analyticity of the increment on
the source ball (second conjunct; `nativeVacuumTerm_envelope`,
`windingRead_summable_and_analyticOnNhd`). -/
theorem twoSlotDiag_defect_le {Hs s₀ : ℝ} (hHs : 1 ≤ Hs) (hs₀ : 0 < s₀)
    {K c₁ I lo : ℝ} (hK : 0 < K) (hc₁ : 0 < c₁) (hI : 1 ≤ I) (hlo : 0 < lo)
    (C : JetFlowConstants) (hCost : lastMode_physicalShellGramCost Hs I lo c₁ C.cΓ ≤ C.cΓ) :
    ∃ L₀ c₀ cd factor : ℝ, 0 < L₀ ∧ 0 < c₀ ∧ 0 < cd ∧ 0 < factor ∧
    ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
      {w : LiquidHoneycombWeights} {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d),
      T.IsMatched →
    ∀ (S : RGTorusShape), rgTorusShapeNorm S ≤ Hs →
    ∀ (G : CoefficientRgSampledPhysicalGrid S) (j : ℕ),
      ‖jetAdaptedMomentumInverse T.native‖ ≤ I →
      lo ≤ (S.scale : ℝ) * infraredScale T.native.shell j →
      infraredScale T.native.shell j ≤ s₀ →
    ∀ {κ ρ : ℝ}, 0 ≤ κ → 0 < ρ →
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
        κ ρ (infraredScale T.native.shell j) →
    ∀ {Rw : ℝ}, 0 < Rw →
    ∀ (radius : Finset CoefficientRgEdge → ℝ≥0), (∀ E, 0 < radius E) →
      (∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ Rw / 2) →
    ∀ (b : ℕ → ℝ),
      (∀ j, (∀ E n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
        (fun t => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField (F := E) j t n α x) p 0 (radius E)) ∧
        ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
          Summable (T.runningSourceWordRow j C.κ C.ρ e) ∧
          (∑' z, T.runningSourceWordRow j C.κ C.ρ e z) * Rw ^ m ≤ b j) →
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
        C.κ C.ρ (infraredScale T.native.shell j) →
    ∀ {Cp : ℝ}, 0 < Cp →
      SourceRGShellBounds T.native j K c₁ C.cΓ (T.shells j) →
      (∀ (l m : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight K (infraredScale T.native.shell j) z ≤
            Cp * (infraredScale T.native.shell j) ^ (1 + (l.2.order + m.2.order))) →
    ∀ (σ : NNReal), 0 < σ →
      firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤ →
    ∀ {κa ρa Cint Cgram Cpoint : ℝ}, 0 ≤ κa → 0 < ρa → 0 ≤ Cpoint →
    ∀ (_Gc : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κa
      (infraredScale T.native.shell j) Cint Cgram),
      (∀ l b : JetLeg × (ℤ × ℤ),
        ‖(sourceRGPairing T.native T.shells j).value l b‖ *
          jetKernelOneStepLineWeight κa (infraredScale T.native.shell j) (l.2 - b.2) ≤
          Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order))) →
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
        κa ρa (infraredScale T.native.shell j) →
    ∀ (B : ℕ → ℕ → ℝ), (∀ f m, 0 ≤ B f m) →
    ∀ (Bfix : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ),
      (4 * (5 / 4 : ℝ)) * Real.sqrt Cgram ≤ ρa →
    ∀ {Cmark Ra : ℝ}, 0 ≤ Cmark → 0 ≤ Ra →
      (Cint / Cgram) *
        ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt κa ρa
          (infraredScale T.native.shell j)).toReal ≤ 1 / 4 →
      2 * (Cpoint / Cgram) * Cmark ≤ 1 / 4 →
      (∀ l : ℕ, l ≠ 0 →
        let a (n : ℕ) := ((8 * (5 / 4 : ℝ)) * Real.sqrt (Cgram * infraredScale T.native.shell j)) ^
          (n + 2) * B (n + 2) l
        Summable a ∧ ∑' n, a n ≤ Cmark * Ra ^ l) →
      (∀ (f l : ℕ) (e : Fin l → CoefficientRgEdge), 2 ≤ f → Bfix f l e ≤ B f l) →
      (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) →
      T.RunningVacuumFixedMarkBudget j κa Bfix →
    let s := infraredScale T.native.shell j
    let N : ℝ := S.scale
    let Λ := c₁ / C.cΓ
    let u := ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt
      C.κ C.ρ s).toReal
    let θ := s * ((Cp / C.cΓ) * factor) / Λ
    Λ * (u + θ * b j) ≤ 1 / 2 →
    ∀ (E : Finset CoefficientRgEdge), nativeWindingThreshold Hs E ≤ S.scale →
    ∀ {n : ℕ} (_site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice S))
      (rad : ℝ≥0), 0 < rad → rad ≤ radius E →
      4 * max 1 (Cpoint / Cgram) * max 1 (4 * Cmark) * Ra * (E.card : ℝ) * rad < 1 →
    (∀ (X : CoefficientRgFiniteSource E), ‖X‖ < rad →
      ‖T.twoSlotDiag G j X - T.shellSource j X‖ ≤
        (5 / 4 : ℝ) * ((4 * Cmark) / (1 - (2 * Ra) * (E.card : ℝ) * rad)) *
            Real.exp (-cd * Real.sqrt (N * s)) +
          2 * ((L₀ * Real.exp (-c₀ * Real.sqrt (N * s)) * s) * (6 * b j))) ∧
    ∀ (X : CoefficientRgFiniteSource E), ‖X‖ < rad →
      AnalyticAt ℂ (fun Y => T.twoSlotDiag G j Y - T.shellSource j Y)
        X := by
  obtain ⟨cd, hcd, hWinding⟩ := nativeVacuumDegreeWinding_le (F := F)
    (zero_lt_one.trans_le hHs) hs₀
  have hρC : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨cMin, hcMinEq, -, hCoefAll⟩ := nativeWindingCoefficient_le (F := F) hHs hK hc₁
    C.cΓ_pos C.κ_pos hρC hI hlo
  have hcMin : cMin ≤ C.cΓ := hcMinEq ▸ hCost
  obtain ⟨L₀, c₀, factor, hL₀, hc₀, hFactor, hCoef⟩ :=
    hCoefAll C.cΓ hcMin C.windingGramReserve
  refine ⟨L₀, c₀, cd, factor, hL₀, hc₀, hcd, hFactor, ?_⟩
  intro β x y hb hx w d T hM S hS G j hInv hStop hsMax κ ρ hκ hρ hV Rw hRw radius hr hPack
    b hAll hUw Cp hCp hShell hPoint σ hσ hMarkedNorm κa ρa Cint Cgram Cpoint hκa hρa hCpoint Gc
    hpoint hUa B hB Bfix hOrd5 Cmark Ra hCmark hRa hOrdSmall hMarkSmall hDeg5 hCap hInput hFix
    s N Λ u θ hArity E hN n site rad hrad hradE hC
  have hs : 0 < s := div_pos T.native.shell.dStar.property (pow_pos zero_lt_two j)
  have hρa4 : 4 * Real.sqrt Cgram ≤ ρa := by
    have := Real.sqrt_nonneg Cgram
    linarith
  -- the unboosted degree caps (damping `1`) from the boosted ones
  have hDeg4 : ∀ m : ℕ, m ≠ 0 →
      let a (n : ℕ) := (8 * Real.sqrt (Cgram * infraredScale T.native.shell j)) ^ (n + 2) *
        B (n + 2) m
      Summable a ∧ ∑' n, a n ≤ (Cmark * 1) * Ra ^ m := by
    intro m hm a
    obtain ⟨h5s, h5⟩ := hDeg5 m hm
    have hle : ∀ n, a n ≤ ((8 * (5 / 4 : ℝ)) *
        Real.sqrt (Cgram * infraredScale T.native.shell j)) ^ (n + 2) * B (n + 2) m := by
      intro n
      have h0 : 0 ≤ Real.sqrt (Cgram * infraredScale T.native.shell j) := Real.sqrt_nonneg _
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (hB _ _)
      nlinarith
    have h0 : ∀ n, 0 ≤ a n := fun n => mul_nonneg (pow_nonneg (by positivity) _) (hB _ _)
    have hsa : Summable a := h5s.of_nonneg_of_le h0 hle
    refine ⟨hsa, ?_⟩
    rw [mul_one]
    exact (hsa.tsum_le_tsum hle h5s).trans h5
  -- the degree tail
  have hradR : (rad : ℝ) ≤ (radius E : ℝ) := by exact_mod_cast hradE
  have hP0 : 0 ≤ Ra * (E.card : ℝ) * rad := by positivity
  have hPacked : (2 * Ra) * (E.card : ℝ) * rad < 1 := by
    have h1 : (1 : ℝ) ≤ max 1 (Cpoint / Cgram) := le_max_left _ _
    have h2 : (1 : ℝ) ≤ max 1 (4 * Cmark) := le_max_left _ _
    have h3 : 1 ≤ max 1 (Cpoint / Cgram) * max 1 (4 * Cmark) := one_le_mul_of_one_le_of_one_le h1 h2
    have h4 : 4 * (Ra * (E.card : ℝ) * rad) ≤
        4 * max 1 (Cpoint / Cgram) * max 1 (4 * Cmark) * Ra * (E.card : ℝ) * rad := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hP0)
        (show (0 : ℝ) ≤ 4 by norm_num)
      calc 4 * (Ra * (E.card : ℝ) * rad) = 4 * (1 * (Ra * (E.card : ℝ) * rad)) := by ring
        _ ≤ 4 * (max 1 (Cpoint / Cgram) * max 1 (4 * Cmark) * (Ra * (E.card : ℝ) * rad)) := this
        _ = _ := by ring
    have h5 : (2 * Ra) * (E.card : ℝ) * rad = 2 * (Ra * (E.card : ℝ) * rad) := by ring
    rw [h5]
    linarith
  have hDisc : ∀ n α x, AnalyticOnNhd ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
        j A n α x) (Metric.ball 0 (rad : ℝ)) := by
    intro n α x A hA'
    obtain ⟨p, hp⟩ := (hAll j).1 E n α x
    have hNorm : ‖A‖ < (radius E : ℝ) := (mem_ball_zero_iff.mp hA').trans_le hradR
    have hEb : A ∈ Metric.eball (0 : CoefficientRgFiniteSource E) (radius E) := by
      rw [← ENNReal.ofReal_coe_nnreal, Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
      exact hNorm
    exact hp.analyticAt_of_mem hEb
  have hradpos : (0 : ℝ) < rad := by exact_mod_cast hrad
  -- the winding readouts
  let ψ : AddChar (ℤ × ℤ) ℂ := (torusFirstStepOrientationCharacter G.twist)⁻¹
  have hψ (z : ℤ × ℤ) : ‖ψ z‖ = 1 := by
    simp only [ψ, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hA : ∀ (f : ℕ) (E : Finset CoefficientRgEdge) (α : Fin f → JetLeg) (z : Fin f → ℤ × ℤ),
      AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField j A f α z) 0 := by
    intro f E α z
    obtain ⟨p, hp⟩ := (hAll j).1 E f α z
    exact hp.analyticAt
  have hBound := hCoef T S hS hInv ψ hψ j hCp hρ hRw hStop hShell hPoint hUw hA (hAll j).2 E hN
  have hε : 0 ≤ L₀ * Real.exp (-c₀ * Real.sqrt (N * s)) * s :=
    mul_nonneg (mul_nonneg hL₀.le (Real.exp_nonneg _)) hs.le
  have hΛ : 0 < Λ := div_pos hc₁ C.cΓ_pos
  have hθ : 0 < θ := div_pos (mul_pos hs (mul_pos (div_pos hCp C.cΓ_pos) hFactor)) hΛ
  have hbj : 0 ≤ b j := by
    have h := (hAll j).2 (m := 1) one_ne_zero (fun _ => Classical.arbitrary _)
    have hρs := hρC
    exact (mul_nonneg (tsum_nonneg fun z => by
      unfold runningSourceWordRow sourceRGFixedMarkWordWeight sourceRGFixedMarkOutgoingWeight
      have := hs
      positivity) (pow_nonneg hRw.le _)).trans h.2
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · -- the diagonal identity
    have hId := T.twoSlotDiag_eq_retained_add_winding_of_calculusConstants hM S hHs hS G j C hI
      hInv hlo hStop hκ hρ hV hRw radius hr hPack b hAll hUw hK hc₁ hCp hCost hShell hPoint σ
      hσ hMarkedNorm hρa hCpoint Gc hpoint hUa B hB Bfix hρa4 hCmark hRa one_pos le_rfl hDeg4
      hOrdSmall hCap hInput hFix E hN site rad hrad hradE hC X hX
    have hDegWind := hWinding T j σ hσ hMarkedNorm hκa hρa hCpoint Gc hpoint hUa B hB Bfix hOrd5
      hCmark hRa hOrdSmall hMarkSmall hDeg5 hCap hInput hFix E hradpos hPacked hDisc S hS G.grid
      hsMax X hX
    have hTail0 := (T.nativeVacuumDegreeTail_le j σ hσ hMarkedNorm hκa hρa hCpoint Gc hpoint hUa
      B hB Bfix hOrd5 hCmark hRa hOrdSmall hMarkSmall hDeg5 hCap hInput hFix E hradpos hPacked
      hDisc 0 X hX).1
    let term := sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
      T.sourceField j X
    have hPlanar : Summable (fun u => ‖term u‖) := by
      refine hTail0.congr fun u => ?_
      have hu : ∃ i, 2 * 0 < u.2.1.degree i + 2 := ⟨0, by omega⟩
      simp only [hu, ite_true]
      rfl
    have hFibre (r : ℕ) : Summable (fun v => term ⟨r, v⟩) :=
      (((summable_sigma_of_nonneg fun u => norm_nonneg (term u)).mp hPlanar).1 r).of_norm
    have hHas := (sourceRGRunningVacuum_hasSum_of_summable T.native T.shells T.prescription
      T.compensated T.sourceField j X hPlanar).sigma (fun r => (hFibre r).hasSum)
    have hXr : ‖X‖ ≤ (radius E : ℝ) := hX.le.trans hradR
    have hRead (part : HmsosSampledShellWindingPart) := nativeWindingRead_prefix_le X
      (fun m e r => hmsosSampledShell_seedWindingTaylorCoefficient
        (torusFirstStepModePeriodLattice S) T.native T.shells T.prescription T.compensated T.seed
        (G.flavorTwist T.native) j ρ C.cΓ part (m := m) G.modes e r)
      ENNReal.toReal_nonneg hθ hΛ.le hbj hRw (NNReal.coe_nonneg _) (hPack E) hε hArity hXr
      (fun r m e => hBound part G.modes r m e)
    -- assemble
    rw [hId, shellSource, ← hHas.tsum_eq]
    have hMain := diagonal_sub_bulk_le_of_prefixes _ _ _ _ hHas.summable hDegWind
      (hRead .principal) (hRead .long)
    refine hMain.trans (le_of_eq ?_)
    ring
  · -- analyticity of the increment on the ball: the three series have uniform envelopes
    have hradRE : (0 : ℝ) < (radius E : ℝ) := by exact_mod_cast hr E
    obtain ⟨hTermAn, env, henv, hEnvLe⟩ := T.nativeVacuumTerm_envelope j σ hσ hMarkedNorm hκa
      hρa hCpoint Gc hpoint hUa B hB Bfix hOrd5 hCmark hRa hOrdSmall hMarkSmall hDeg5 hCap hInput
      hFix E hradpos hPacked hDisc
    let term (Y : CoefficientRgFiniteSource E) (u : SourceRGRunningVacuumIndex) :=
      sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated T.sourceField j Y u
    let g (u : SourceRGRunningVacuumIndex) (Y : CoefficientRgFiniteSource E) : ℂ :=
      if ∃ i, 2 * G.modes < u.2.1.degree i + 2 then 0 else term Y u
    have hgLe : ∀ u (Y : CoefficientRgFiniteSource E), ‖Y‖ < rad → ‖g u Y‖ ≤ env u := by
      intro u Y hY
      by_cases h : ∃ i, 2 * G.modes < u.2.1.degree i + 2
      · simp only [g, h, ite_true, norm_zero]
        exact (norm_nonneg _).trans (hEnvLe u Y hY)
      · simp only [g, h, ite_false]
        exact hEnvLe u Y hY
    have hgAn : ∀ u, AnalyticOnNhd ℂ (g u) (Metric.ball 0 (rad : ℝ)) := by
      intro u
      by_cases h : ∃ i, 2 * G.modes < u.2.1.degree i + 2
      · simp only [g, h, ite_true]
        exact analyticOnNhd_const
      · simp only [g, h, ite_false]
        exact hTermAn u
    have hW (part : HmsosSampledShellWindingPart) := windingRead_summable_and_analyticOnNhd (E := E)
      (fun m e r => hmsosSampledShell_seedWindingTaylorCoefficient
        (torusFirstStepModePeriodLattice S) T.native T.shells T.prescription T.compensated T.seed
        (G.flavorTwist T.native) j ρ C.cΓ part (m := m) G.modes e r)
      ENNReal.toReal_nonneg hθ hΛ.le hbj hRw hradRE (hPack E) hε hArity
      (fun r m e => hBound part G.modes r m e)
    let read (part : HmsosSampledShellWindingPart) (Y : CoefficientRgFiniteSource E) :=
      ∑' r, ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, Y (e i)) *
        hmsosSampledShell_seedWindingTaylorCoefficient
          (torusFirstStepModePeriodLattice S) T.native T.shells T.prescription T.compensated
          T.seed (G.flavorTwist T.native) j ρ C.cΓ part (m := m) G.modes (Subtype.val ∘ e) r
    have hEq : ∀ Y : CoefficientRgFiniteSource E, ‖Y‖ < rad →
        T.twoSlotDiag G j Y - T.shellSource j Y =
          (∑' u, g u Y) + read .principal Y + read .long Y - ∑' u, term Y u := by
      intro Y hY
      have hIdY := T.twoSlotDiag_eq_retained_add_winding_of_calculusConstants hM S hHs hS
        G j C hI hInv hlo hStop hκ hρ hV hRw radius hr hPack b hAll hUw hK hc₁ hCp hCost hShell
        hPoint σ hσ hMarkedNorm hρa hCpoint Gc hpoint hUa B hB Bfix hρa4 hCmark hRa one_pos le_rfl
        hDeg4 hOrdSmall hCap hInput hFix E hN site rad hrad hradE hC Y hY
      have hSumTerm : Summable (fun u => ‖term Y u‖) :=
        henv.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => hEnvLe u Y hY)
      have hgS : Summable (fun u => ‖g u Y‖) :=
        henv.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => hgLe u Y hY)
      have hRet : HasSum (fun r => T.nativeRetainedVacuumOrder G j Y r) (∑' u, g u Y) :=
        hgS.of_norm.hasSum.sigma (fun r => (hgS.of_norm.sigma_factor r).hasSum)
      have hYR : ‖Y‖ < (radius E : ℝ) := hY.trans_le hradR
      have hP := (hW .principal).1 Y hYR
      have hL := (hW .long).1 Y hYR
      rw [hIdY, shellSource, ← (sourceRGRunningVacuum_hasSum_of_summable
        T.native T.shells T.prescription T.compensated T.sourceField j Y hSumTerm).tsum_eq]
      congr 1
      exact ((hRet.add hP).add hL).tsum_eq
    have hΦ : AnalyticOnNhd ℂ (fun Y => (∑' u, g u Y) + read .principal Y + read .long Y -
        ∑' u, term Y u) (Metric.ball 0 (rad : ℝ)) := by
      have h1 := analyticOnNhd_tsum_of_ballEnvelope g env henv hgAn hgLe
      have h2 := (hW .principal).2.mono (Metric.ball_subset_ball hradR)
      have h3 := (hW .long).2.mono (Metric.ball_subset_ball hradR)
      have h4 := analyticOnNhd_tsum_of_ballEnvelope (fun u Y => term Y u) env henv hTermAn hEnvLe
      exact ((h1.add h2).add h3).sub h4
    have hXmem : X ∈ Metric.ball (0 : CoefficientRgFiniteSource E) (rad : ℝ) := by simpa using hX
    refine (hΦ X hXmem).congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hXmem] with Y hY
    exact (hEq Y (by simpa using hY)).symm

/-- Every hybrid prefix vanishes at zero source when its bulk endpoint does. -/
theorem physicalT3NativeHybridOf_zero_source {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j) {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes)
    (bulk : CoefficientRgFiniteSource E → ℂ) (hbulk : bulk 0 = 0) (j k : ℕ) :
    physicalT3NativeHybridOf G A u UV Pin bulk j k 0 = 0 := by
  unfold physicalT3NativeHybridOf
  split_ifs <;> simp [hbulk]

/-- The two-slot hybrid at any index vanishes at zero source. -/
theorem twoSlotHybrid_zero {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes) (j k : ℕ) :
    T.twoSlotHybrid G UV j j k 0 = 0 := by
  unfold twoSlotHybrid physicalT3NativeHybridTwoSlot
  exact physicalT3NativeHybridOf_zero_source _ _ _ _ _ _ (T.shellSource_zero E j) j k

/-- **The sourced one-shell defect at `j ≥ 1` from the pointwise bound** (helper: both premises
are the two conjuncts of `twoSlotDiag_defect_le`). The pointwise bound
is the output of `twoSlotDiag_defect_le` with `nativeDefectBound_le_dyadic`; `bulk 0 = 0` is
`shellSource_zero`; the Taylor rows come from `sourceCauchyTaylorRowsStatement_holds`. -/
theorem twoSlotHybrid_shellDefectOf_of_bound_of_analytic {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes) (j : ℕ) {R M c r : ℝ}
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hrR : r < R)
    (hBound : ∀ X : CoefficientRgFiniteSource E, ‖X‖ < R →
      ‖T.twoSlotHybrid G UV j j j X - T.twoSlotHybrid G UV j j (j + 1) X‖ ≤
        M * ((2 : ℝ) ^ (-(j : ℝ) / 2) *
          Real.exp (-c * Real.sqrt ((S.scale : ℝ) * infraredScale T.native.shell j))))
    (hAn : ∀ X : CoefficientRgFiniteSource E, ‖X‖ < R →
      AnalyticAt ℂ (fun Y => T.twoSlotHybrid G UV j j j Y -
        T.twoSlotHybrid G UV j j (j + 1) Y) X) :
    PhysicalT3NativeSourcedShellDefectOf G (Weak51.movingNativeChart T.outer)
      (PhysicalT2BulkHistory.state (Weak51.movingNativeChart T.outer) T.compensated) UV
      (fun k X => physicalT3HybridPreparedTwoSlot G (Weak51.movingNativeChart T.outer) k
        (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k)
        (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField k X))
      (T.shellSource j) j r (2 * Real.exp 1 * max M 1 / R) c := by
  have hfac : 0 ≤ (2 : ℝ) ^ (-(j : ℝ) / 2) *
      Real.exp (-c * Real.sqrt ((S.scale : ℝ) * infraredScale T.native.shell j)) := by positivity
  have h0 : T.twoSlotHybrid G UV j j j 0 - T.twoSlotHybrid G UV j j (j + 1) 0 = 0 := by
    rw [T.twoSlotHybrid_zero, T.twoSlotHybrid_zero, sub_zero]
  exact sourceCauchyTaylorRowsStatement_holds E
    (fun X => T.twoSlotHybrid G UV j j j X - T.twoSlotHybrid G UV j j (j + 1) X) R M _ r hM hfac
    hr hrR h0 hAn hBound

/-- **Cauchy Taylor rows of the diagonal increment** `T.twoSlotDiag G j − T.shellSource j` at
every shell `j` (also `j = 0`), from the pointwise bound and analyticity on the ball (the two
conjuncts of `twoSlotDiag_defect_le`); `sourceCauchyTaylorRowsStatement_holds`. -/
theorem twoSlotDiag_taylorRows_of_bound_of_analytic {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) {E : Finset CoefficientRgEdge} (j : ℕ) {R M c r : ℝ}
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hrR : r < R)
    (hBound : ∀ X : CoefficientRgFiniteSource E, ‖X‖ < R →
      ‖T.twoSlotDiag G j X - T.shellSource j X‖ ≤
        M * ((2 : ℝ) ^ (-(j : ℝ) / 2) *
          Real.exp (-c * Real.sqrt ((S.scale : ℝ) * infraredScale T.native.shell j))))
    (hAn : ∀ X : CoefficientRgFiniteSource E, ‖X‖ < R →
      AnalyticAt ℂ (fun Y => T.twoSlotDiag G j Y - T.shellSource j Y) X) :
    Nonempty (HmsosSampledScalarTaylorRows E r (2 * Real.exp 1 * max M 1 / R)
      ((2 : ℝ) ^ (-(j : ℝ) / 2) *
        Real.exp (-c * Real.sqrt ((S.scale : ℝ) * infraredScale T.native.shell j)))
      (fun X => T.twoSlotDiag G j X - T.shellSource j X)) := by
  have hfac : 0 ≤ (2 : ℝ) ^ (-(j : ℝ) / 2) *
      Real.exp (-c * Real.sqrt ((S.scale : ℝ) * infraredScale T.native.shell j)) := by positivity
  have h0 : T.twoSlotDiag G j (0 : CoefficientRgFiniteSource E) -
      T.shellSource j (0 : CoefficientRgFiniteSource E) = 0 := by
    rw [T.twoSlotDiag_zero, T.shellSource_zero E j, sub_zero]
  exact sourceCauchyTaylorRowsStatement_holds E
    (fun X => T.twoSlotDiag G j X - T.shellSource j X) R M _ r hM hfac hr hrR h0 hAn hBound

/-- **The `j`-decay of the defect bound.** With the damping `Cmark ≤ D·2^{−3j/4}` and
`s_j b_j ≤ D·2^{−3j/4}` (growth `7/6`: `nativeVacuumMark_damped_sevenSixths`,
`nativeVacuum_scale_mul_growth_le`), the bound of `twoSlotDiag_defect_le` is at most
`(5D/gap + 12 L₀ D) · 2^{−j/2} e^{−min(cd, c₀) √(N s_j)}`. -/
theorem nativeDefectBound_le_dyadic (j : ℕ) {Cmark gap L₀ s bj D cd c₀ Y : ℝ}
    (hgap : 0 < gap) (hL₀ : 0 ≤ L₀) (hD : 0 ≤ D)
    (hCm : Cmark ≤ D * dyadicWeight (3 / 4) j) (hsb : s * bj ≤ D * dyadicWeight (3 / 4) j) :
    (5 / 4 : ℝ) * ((4 * Cmark) / gap) * Real.exp (-cd * Real.sqrt Y) +
        2 * ((L₀ * Real.exp (-c₀ * Real.sqrt Y) * s) * (6 * bj)) ≤
      (5 * D / gap + 12 * L₀ * D) *
        ((2 : ℝ) ^ (-(j : ℝ) / 2) * Real.exp (-(min cd c₀) * Real.sqrt Y)) := by
  set q : ℝ := (2 : ℝ) ^ (-(j : ℝ) / 2)
  set E := Real.exp (-(min cd c₀) * Real.sqrt Y)
  have hw : dyadicWeight (3 / 4) j ≤ q := by
    rw [dyadicWeight_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hY : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg Y
  have h1 : Real.exp (-cd * Real.sqrt Y) ≤ E := by
    apply Real.exp_le_exp.mpr
    have := min_le_left cd c₀
    nlinarith
  have h2 : Real.exp (-c₀ * Real.sqrt Y) ≤ E := by
    apply Real.exp_le_exp.mpr
    have := min_le_right cd c₀
    nlinarith
  have hDq : D * dyadicWeight (3 / 4) j ≤ D * q := mul_le_mul_of_nonneg_left hw hD
  have hq : 0 ≤ q := by positivity
  have hE : 0 ≤ E := Real.exp_nonneg _
  have t1 : (5 / 4 : ℝ) * ((4 * Cmark) / gap) * Real.exp (-cd * Real.sqrt Y) ≤
      (5 * D / gap) * (q * E) := by
    have hc : Cmark ≤ D * q := hCm.trans hDq
    calc (5 / 4 : ℝ) * ((4 * Cmark) / gap) * Real.exp (-cd * Real.sqrt Y)
        = (5 / gap) * Cmark * Real.exp (-cd * Real.sqrt Y) := by field_simp
      _ ≤ (5 / gap) * (D * q) * E := by
        gcongr
      _ = _ := by ring
  have t2 : 2 * ((L₀ * Real.exp (-c₀ * Real.sqrt Y) * s) * (6 * bj)) ≤
      (12 * L₀ * D) * (q * E) := by
    calc 2 * ((L₀ * Real.exp (-c₀ * Real.sqrt Y) * s) * (6 * bj))
        = 12 * L₀ * Real.exp (-c₀ * Real.sqrt Y) * (s * bj) := by ring
      _ ≤ 12 * L₀ * E * (D * q) := by
        have hsb' := hsb.trans hDq
        have hl : 0 ≤ 12 * L₀ * Real.exp (-c₀ * Real.sqrt Y) := by positivity
        calc 12 * L₀ * Real.exp (-c₀ * Real.sqrt Y) * (s * bj)
            ≤ 12 * L₀ * Real.exp (-c₀ * Real.sqrt Y) * (D * q) :=
              mul_le_mul_of_nonneg_left hsb' hl
          _ ≤ 12 * L₀ * E * (D * q) := by gcongr
      _ = _ := by ring
  calc _ ≤ (5 * D / gap) * (q * E) + (12 * L₀ * D) * (q * E) := add_le_add t1 t2
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt


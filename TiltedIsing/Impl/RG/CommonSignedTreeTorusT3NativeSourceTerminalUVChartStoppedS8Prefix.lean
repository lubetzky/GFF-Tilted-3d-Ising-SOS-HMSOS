-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8PrefixOrigin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8RegularCaps

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal NNReal

local instance stoppedS8PrefixOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Even external degree and balanced flavors for the decoded sourced chart. -/
@[expose] def stoppedS8ChartSupport (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (v : SourcedJetChart Γ) : Prop :=
  (∀ n α z, ¬ Even (n + 2) → sourcedJetChartDecode Γ e 2 κ ρ s v n α z = 0) ∧
  (∀ n α z, ¬ InfraredBalancedLabels (fun i => (α i).1) →
    sourcedJetChartDecode Γ e 2 κ ρ s v n α z = 0)

/-- Run the balanced regular-shell induction on the selected trajectory.
The UV replacement is read in the grid coordinates of the same stop. -/
theorem s8Stopped_balancedPrefix_of_restart_and_sampledCaps
    (C : JetFlowConstants)
    (H I lo hi κ cPlanar a K Cp sMax cap bulkMax Aerr : ℝ)
    (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo) (hκ : 0 < κ)
    (hcPlanar : 0 < cPlanar) (ha : 0 < a) (hCp : 0 ≤ Cp)
    (hsMax : 0 < sMax) (hcap : 0 < cap)
    (hBulkMax : 0 ≤ bulkMax) (hAerr : 0 ≤ Aerr)
    (hKcap : κ + cap + a * Real.sqrt (Real.sqrt 2) ≤ K) :
    let cg := lastMode_physicalShellGramCost H I lo C.c₁ cPlanar
    let Λ := C.c₁ / cg
    let L := max Λ ((Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
    cg ≤ C.cΓ → 50 * Real.sqrt cg ≤ C.ρ →
    ∃ c Lp q factor : ℝ, ∃ hc : 0 < c, c ≤ cap ∧ 0 ≤ Lp ∧ 0 < q ∧ 0 < factor ∧
    ∀ (E : Finset CoefficientRgEdge), E.Nonempty → ∃ N₀ : ℕ,
    ∀ (rate rate' : ℝ), 0 < rate' → rate' < rate → rate ≤ q →
    ∃ B ≥ 0, ∃ d₀ > 0, ∃ ε > 0,
    ∀ {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
      {β d : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal d)
      (critical : SourceCriticalCoordinates) (rUV : ℝ),
    let T := p.toNativeTrajectory hm critical
    let G := p.G
    let Γ := torusFirstStepModePeriodLattice p.T
    let D := T.native
    let O := S.P.O p.i p.y
    let A := movingNativeChart O
    let u := PhysicalT2BulkHistory.state A T.compensated
    let τ := G.flavorTwist D
    let s := infraredScale D.shell
    let N : ℝ := p.T.scale
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT G p.frame
      O (S.P.cut p.i) rUV G.sites E
    T.IsMatched → rgTorusShapeNorm p.T ≤ H → N₀ ≤ p.T.scale →
    ‖jetAdaptedMomentumInverse D‖ ≤ I →
    ∀ (selected : Fin 2 → Fin G.modes),
    let J := p.frame.J
    PhysicalT3TerminalGeometry G A u selected J lo hi →
    let e := fun i : Fin (Fintype.card E) =>
      selectedPatchFourierCoord ((Fintype.equivFin E).symm i).val.1
    let eQ := fun i => (e i : (ℤ × ℤ) ⧸ Γ)
    let sites := stoppedSourceSites p.T E
    let χ := canonicalLegCharacter τ
    ∀ (baseMass coldMass bulkError M initialPrice rateBulk U : ℝ)
      (X : CoefficientRgFiniteSource E) (R : NNReal)
      (Q Qplane : ℕ → FiniteVolumeJetChart Γ)
      (P Pwide : ℕ → SourcedJetChart Γ) (seed : SourcedJetChart Γ),
    κ + c ≤ C.κ →
    0 ≤ U →
    0 ≤ bulkError → 0 ≤ M → M ≤ ε → initialPrice ≤ ε →
    rate ≤ rateBulk → s 0 ≤ sMax →
    0 ≤ coldMass → coldMass ≤ d₀ → L * baseMass ≤ 1 / 4 → bulkError ≤ bulkMax →
    Λ * U + ((Cp / cg) * factor) * s 0 ^ 2 * M ≤ 1 →
    let price := max initialPrice ((2 * Λ * bulkError + Lp) * M)
    let V := sourceRGSourceFreeInput D T.shells T.prescription T.compensated
    let field k n := sourceRGSourceFieldDifference D T.shells T.prescription T.compensated T.sourceField k X (n+2)
    let row k : SourcedJetRows Γ := fun n α z =>
      (∏ i, χ (α i) (infraredTorusImageEquiv Γ (z i, 0))) *
        planarSourcedPeriodization Γ (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype) (field k) n α z
    ∀ (hV : ∀ j, (V j).FiniteAt (κ+c) C.ρ (s j)),
    let Qwide j := G.periodize D (add_nonneg hκ.le hc.le) (zero_lt_one.trans_le C.rho_ge_one) j (V j) (hV j)
    let wave (l : JetLeg) (z : (ℤ × ℤ) ⧸ Γ) : GeneratorSpace G.modes := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 z
    let project (j : ℕ) : Algebra G.modes →ₐ[ℂ] Algebra G.modes := ExteriorAlgebra.map (G.projection D j)
    let aug (U : Algebra G.modes) (j : ℕ) : ℂ :=
      grassmannScalarPart G.modes (physicalT3RegularMoment G A u U j)
    let prep (U : Algebra G.modes) (j : ℕ) : Algebra G.modes := physicalT3NativeRegularPrepared G A u U j
    let read (j : ℕ) (v : SourcedJetChart Γ) : Algebra G.modes := sourcedJetChartPolynomial Γ eQ κ C.ρ (s j) (2 * G.modes) wave v
    let Good (j : ℕ) (v : SourcedJetChart Γ) : Prop :=
      aug (UV 0) j ≠ 0 ∧ aug (UV X) j ≠ 0 ∧
      stoppedS8ChartSupport Γ eQ κ C.ρ (s j) v ∧
      project j (prep (UV X) j - prep (UV 0) j) = project j (read j v)
    let growth (j : ℕ) := (7 / 3 : ℝ) ^ j
    GrassmannEven (UV 0) → GrassmannEven (UV X) →
    aug (UV 0) 0 ≠ 0 → aug (UV X) 0 ≠ 0 →
    stoppedS8ChartSupport Γ sites κ C.ρ (s 0) seed →
    project 0 (prep (UV X) 0 - prep (UV 0) 0) =
      project 0 (sourcedJetChartPolynomial Γ sites κ C.ρ (s 0) (2 * G.modes)
        (fun a z => physicalT3SiteGenerator G A (a, z)) seed) →
    ‖seed - P 0‖ ≤ initialPrice * Real.exp (-rate * Real.sqrt (N * s 0)) →
    (∀ j, ‖P j‖ ≤ growth j * M) →
    (∀ j ≤ J, max ‖Q j‖ ‖Qplane j‖ ≤ baseMass + Aerr * coldMass) →
    (∀ j ≤ J,
      sourcedJetChartDecode Γ sites 2 κ C.ρ (s j) (P j) = row j ∧
      sourcedJetChartDecode Γ sites 2 (κ+c) C.ρ (s j) (Pwide j) = row j) →
    (∀ j < J,
      SourceRGShellBounds D j K C.c₁ cPlanar (T.shells j) ∧
      (∀ (l r : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing D (T.shells j)).value (l, z) (r, 0)‖ *
          jetKernelOneStepLineWeight K (s j) z ≤ Cp * s j ^ (1 + (l.2.order + r.2.order))) ∧
      WitnessGridChartBalanced (Q j) ∧ project j (prep (UV 0) j) = project j (G.read D κ C.ρ j (Q j)) ∧
      ‖Q j - Qplane j‖ ≤ bulkError * Real.exp (-rateBulk * Real.sqrt (N * s j)) ∧
      finiteVolumeJetChartDecode Γ κ C.ρ (s j) (Qplane j) =
        finiteVolumeJetChartDecode Γ (κ+c) C.ρ (s j) (Qwide j) ∧
      (V j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal U ∧
      planarSourcedJetRowNorm e (field j) 2 (κ+c) C.ρ (s j) ≤ ENNReal.ofReal (growth j * M) ∧
      let ζ := T.prescription.normalization j
      |T.normalization.z (j + 1)| ≤ 1 / 192 ∧
      SourceRGOrdinaryWickWordBudget (sourceRGPairing D T.shells j)
        (T.runningSourceInput j E) C.ρ (s j) ζ R) →
    ∃ chart : ℕ → SourcedJetChart Γ, chart 0 = seed ∧ ∀ j ≤ J,
      Good j (chart j) ∧
      L * max ‖Q j‖ ‖Qplane j‖ + L * s j ^ 2 * max ‖chart j‖ ‖P j‖ ≤ 1 ∧
      ‖chart j - P j‖ ≤ growth j * (price * B * Real.exp (-rate' * Real.sqrt (N * s j))) := by
  intro cg Λ L hCost hDegree
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨c, Lp, q, factor, hc, hcCap, hLp, hq, hf, hPrefix⟩ :=
    Packet8NativeTrajectoryAt.nativeState_balancedSourcedCharts_through_stop_of_stoppedPlanarMass
      H I lo κ C.ρ C.c₁ cPlanar a K Cp sMax cap bulkMax Aerr
      hH hI hlo hκ hρ C.c₁_pos hcPlanar ha hCp
      hsMax hcap hBulkMax hAerr hKcap hDegree
  refine ⟨c, Lp, q, factor, hc, hcCap, hLp, hq, hf, ?_⟩
  intro E hE
  obtain ⟨N₀, hPrefix⟩ := hPrefix E hE
  refine ⟨N₀, ?_⟩
  intro rate rate' hr' hRates hRateQ
  obtain ⟨B, hB, d₀, hd₀, ε, hε, hPrefix⟩ := hPrefix rate rate' hr' hRates hRateQ
  refine ⟨B, hB, d₀, hd₀, ε, hε, ?_⟩
  intro F W S β d Nseed p hm critical rUV T G Γ D O A u τ s N UV
    hMatched hShape hN hInv selected J hGeo e eQ sites χ
    baseMass coldMass bulkError M initialPrice rateBulk U X R Q Qplane P Pwide seed
    hWideRate hU hErr hM hME hPrice hRateBulk hsMax hCold hColdCap hBase hBulkCap hReserve
    price V field row hV Qwide wave project aug prep read Good growth
    hEven₀ hEven₁ hAug₀ hAug₁ hSeedSupport hRead hInitial hGrowth hOrdinary hDecode hRegular
  obtain ⟨hStop, hEven', hBalanced', hRead'⟩ :=
    p.stoppedPrefix_origin_of_balancedRestart hm critical E X rUV κ C.ρ lo hi selected J P seed M
      hGeo hGrowth hSeedSupport.1 hSeedSupport.2 hRead
  have hSites : sites = eQ := stoppedSourceSites_eq_planarSiteClasses p.T E
  have hDecode' : ∀ j ≤ J,
      sourcedJetChartDecode Γ eQ 2 κ C.ρ (s j) (P j) = row j ∧
      sourcedJetChartDecode Γ eQ 2 (κ+c) C.ρ (s j) (Pwide j) = row j := by
    simpa only [hSites] using hDecode
  have hShellCaps j (hj : j < J) := by
    obtain ⟨hShell, hPoint, hBal, hRead, hError, hDecode, hNorm, hMass, hz, hWick⟩ :=
      hRegular j hj
    exact T.stoppedRegularCaps_of_sampledBulk_and_pinnedMass hMatched G (UV 0) C
      j hWideRate hU hCost hz X R (Q j) (Qplane j) (Qwide j)
      ⟨hBal, hRead, hError, hDecode⟩ hNorm hShell hPoint hMass hWick
  obtain ⟨chart, hZero, hChart⟩ := hPrefix T hMatched G hShape hN hInv (UV 0) (UV X) hEven₀ hEven₁
    (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm J
    baseMass coldMass bulkError M initialPrice rateBulk U X R Q Qplane P Pwide seed
    hErr hM hME hPrice hRateBulk hsMax hCold hColdCap hBase hBulkCap hReserve hV
    ⟨hAug₀, hAug₁, hEven', hBalanced', hRead'⟩ hInitial hStop hOrdinary hDecode' hShellCaps
  refine ⟨chart, hZero, ?_⟩
  intro j hj
  obtain ⟨⟨ha₀, ha₁, hOdd, hBalanced, hRead⟩, hBudget, hDiff⟩ := hChart j hj
  exact ⟨⟨ha₀, ha₁, ⟨hOdd, hBalanced⟩, hRead⟩, hBudget, hDiff⟩

end TiltedIsing.Impl.RG.Packet3

end

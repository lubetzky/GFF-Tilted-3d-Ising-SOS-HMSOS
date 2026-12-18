-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSampledRegularDisc
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceChartBudget
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSourceIdentification
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceFreeActivity
import TiltedIsing.Impl.RG.CoefficientRgMovingPackingIndependence
import Mathlib.Tactic

/-! # Pinned patch costs for the positive-degree sampled ultraviolet rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- A signed first integration summand can be evaluated in the packing
chosen by the regular fat-chart bound. The coefficient, native chart,
source and window remain fixed (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosMovingFirstStepSourceSummand_packing_independent
    [LinearOrder FieldOccurrence] {F : RGAdmissible (ℝ × ℝ)}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
    {ι : Type} {Cf : FirstStepFamilyConstants}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : FirstStepFamilyData ι Cf)
    (L L' : ℕ+) (packing packing' : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (z : ι) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (U : Finset FieldOccurrence) :
    hmsosMovingFirstStepSourceSummand Q D L' packing' sites z E A U =
      hmsosMovingFirstStepSourceSummand Q D L packing sites z E A U := by
  funext i
  unfold hmsosMovingFirstStepSourceSummand
  split_ifs
  · simp only [firstStepFamilySourceCombinedLogCoefficient, firstStepFamilySourceCombinedSeriesTerm,
      firstStepFamilySourceCombinedCumulant_packing_independent L L' packing packing']
  · rfl

/-- When the source orbits are injective, the constant positive source
projects to a weight of norm at most that constant on each edge. -/
theorem hmsosSampledUV_projectedSource_norm_le
    (T : RGTorusShape) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hA : ‖A‖ ≤ ρ)
    (hProj : Function.Injective (fun e : E => rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)))
    (e : RGTorusEdgeOrbit T) :
    ‖torusFirstStepProjectSources T E A e‖ ≤ ρ := by
  let P := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
  let j := Finset.equivMap torusFirstTreesPlanarSourceEquiv.symm.toEmbedding E
  have hInj : Function.Injective (fun f : P => rgPlanarEdgeOrbit T f.val.val) := by
    intro f g he
    apply j.symm.injective
    apply hProj
    have hEdge (u : P) : torusFirstStepSourceEdge (j.symm u).val = u.val.val :=
      congrArg Subtype.val (congrArg Subtype.val (j.apply_symm_apply u))
    simpa only [hEdge] using he
  have h := torusFirstTrees_projectedSource_norm_le T P (A ∘ j.symm) ρ hρ
    (fun t => (norm_le_pi_norm A _).trans hA) hInj e
  rw [hmsosSampledUVProjectedSource_eq_literal T E A] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The exact node-budget input for the signed positive-degree pinned
fibre comparison. The interaction label uses the pressure reserve
including the projected source, and the free label pays the actual
centred edge charge (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPinnedChartCosts_of_pressureFloor
    (F : RGAdmissible (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure B reserve : ℝ) (hp : 0 < pressure) (hB : 1 ≤ B) :
    let c₀ := Real.sqrt (pressure / 16)
    ∃ (L : ℕ+) (packing : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (K₀ Rfree : ℝ),
      1 ≤ K₀ ∧ 0 < Rfree ∧
      ∀ᶠ β in atTop, ∀ (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
        (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
        {T : RGTorusShape} (hT : T ∈ F.tori) (hN : 18 * F.shapeConstant < (T.scale : ℝ))
        (w : LiquidHoneycombWeights), pressure ≤ freeDimerPressure w →
      ∀ (y : Fin 3 → ℂ), IsUnitTwist y →
      ∀ (E : Finset CoefficientRgEdge) (a ρ : ℝ) (ha : a ≤ F.cstar), 0 ≤ ρ →
        reserve + ρ ≤ pressure / 16 →
        Function.Injective (fun e : E => rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)) →
      let Γ := rgPeriodLattice T.basis
      let marks := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
      let saturated := torusFirstStepProjectSources T E (fun _ => (ρ : ℂ))
      let base := lastModeUV_regularInteractionActivity Q hT K₀ pressure a ha
      let activity := torusFirstTreesCombinedActivity (F := marks) w y (fun _ => (ρ : ℂ))
        (fun P => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier P (fun _ => (ρ : ℂ))‖ * base P)
        (ENNReal.ofReal (Rfree ^ 2))
      ∀ (q : TorusFirstTreesInput T marks) (p : TorusFirstTreesPlanarInput)
        (hi : Set.InjOn (quotientHex Γ) (p.support : Set HexVertex)),
      p.project T hi = Sum.map id Subtype.val q →
      (∀ P, q = Sum.inl P → (rgTorusPatternSize P : ℝ) < a * (T.scale : ℝ)) →
      (∀ P, p = Sum.inl P →
        (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) ∧
        Set.InjOn (QuotientAddGroup.mk' Γ)
          (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord)) →
      let input b := hmsosSampledUVLabelInput p b
      let chart b := hmsosSampledUVSourceChart (input b)
      let hj (b : HmsosSampledUVLabel p) : Set.InjOn (quotientHex Γ)
          (rgPlanarPatternSupportFinset (chart b).1 : Set HexVertex) := by
        rw [hmsosSampledUVLabelInput_chart_support p b]
        exact hi
      let patch b := (firstTreeCanonicalInputData L (packing w) (chart b)).2.2
      let ST b := torusFirstStepCanonicalProjectedPatch T L (packing w) (chart b) (hj b)
      let K b := rgTorusPatchMatrix (ST b) (torusEntropyPatches_actualBerezinPatchKernel T w y)
      let bare b := (input b).elim (firstTreeCanonicalInputCoefficient Q w y)
        (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e))
      (∀ b, (bare b ≠ 0 → (K b).det ≠ 0) ∧
        (hmsosSampledUVPlanarBase Q w (input b) ≠ 0 →
          (selectedPatchMatrix (patch b) w).det ≠ 0)) ∧
      (∑ b, ENNReal.ofReal (‖torusFirstTreesInputSourceFactor saturated q‖ *
        lastMode_movingVacuumNodeBudget (patch b) (bare b) (K b).det c₀ B reserve)) ≤ activity q := by
  intro c₀
  obtain ⟨L, K₀, hK₀, packing, hinteraction⟩ :=
    lastModeUV_regularInteractionBudget_uniform_of_pressureFloor F hexistence hparity pressure hp B hB
  obtain ⟨Rfree, hRfree, hfree⟩ := lastModeUV_freeEdgeBudget_le_saturated c₀ B reserve hB
  refine ⟨L, packing, K₀, Rfree, hK₀, hRfree, ?_⟩
  filter_upwards [hinteraction] with β hinteraction
  intro hβ ξ hξ Q T hT hN w hw y hy E a ρ ha hρ hReserve hProj Γ marks saturated base activity
    q p hi hproj hTorus hPlanar input chart hj patch ST K bare
  have hSat (e : RGTorusEdgeOrbit T) : ‖saturated e‖ ≤ ρ :=
    hmsosSampledUV_projectedSource_norm_le T E _ hρ
      (by rw [pi_norm_le_iff_of_nonneg hρ]; intro e; simp [Complex.norm_real, abs_of_nonneg hρ]) hProj e
  revert hi hproj hTorus hPlanar input chart hj patch ST K bare
  cases p with
  | inl P =>
    intro hi hproj hTorus hPlanar input chart hj patch ST K bare
    cases q with
    | inr e => cases hproj
    | inl Pt =>
      have hPt : torusFirstTrees_projectPlanarPattern T P hi = Pt := Sum.inl.inj hproj
      have hsize := torusFirstStep_projectPlanarPattern_size T P hi
      rw [hPt] at hsize
      change Pt.val.card = rgPlanarPatternSize P at hsize
      have hlocal := hinteraction hβ ξ hξ Q w hw hT P hi (hPlanar P rfl).1 y hy.1 hy.2.1 hy.2.2
        reserve ρ hReserve
      refine ⟨hlocal.1, ?_⟩
      have hbase : base Pt = lastMode_movingVacuumActiveActivity Q K₀ pressure P := by
        rw [← hPt]
        exact lastModeUV_regularInteractionActivity_eq_of_projectedLift Q hT K₀ pressure a ha P hi
          (hPlanar P rfl).2 (hPt.symm ▸ hTorus Pt rfl)
      have hSource : ‖rgTorusPatternSourceMultiplier Pt saturated‖ ≤ Real.exp (ρ * rgPlanarPatternSize P) := by
        have h := rgTorusPatternSourceMultiplier_norm_le Pt saturated Pt.val ρ
          (fun e _ => hSat e) (fun _ he hne => (hne he).elim)
        simpa only [Finset.inter_self, hsize] using h
      have hConst : 1 ≤ ‖rgTorusPatternSourceMultiplier Pt (fun _ => (ρ : ℂ))‖ := by
        rw [rgTorusPatternSourceMultiplier, norm_prod]
        simp only [Complex.norm_exp, Complex.ofReal_re]
        rw [← Real.exp_sum]
        exact Real.one_le_exp (Finset.sum_nonneg fun _ _ => hρ)
      change (∑ b, ENNReal.ofReal (‖rgTorusPatternSourceMultiplier Pt saturated‖ *
        lastMode_movingVacuumNodeBudget (patch b) (bare b) (K b).det c₀ B reserve)) ≤ _
      calc
        _ ≤ ∑ b, ENNReal.ofReal (Real.exp (ρ * rgPlanarPatternSize P) *
            lastMode_movingVacuumNodeBudget (patch b) (bare b) (K b).det c₀ B reserve) :=
          Finset.sum_le_sum fun b _ => ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hSource (lastMode_movingVacuumNodeBudget_nonneg
              _ _ _ _ _ _ ((zero_le_one : (0 : ℝ) ≤ 1).trans hB)))
        _ ≤ base Pt := by rw [hbase]; exact hlocal.2
        _ ≤ activity (Sum.inl Pt) := by
          change base Pt ≤ ENNReal.ofReal _ * base Pt
          exact le_mul_of_one_le_left bot_le (by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal hConst)
  | inr e =>
    intro hi hproj hTorus hPlanar input chart hj patch ST K bare
    cases q with
    | inl P => cases hproj
    | inr f =>
      let u := torusFirstTreesPlanarSourceEquiv e
      have hq : rgPlanarEdgeOrbit T e.val = f.val := Sum.inr.inj hproj
      have hEdge : torusFirstStepSourceEdge u = e.val :=
        congrArg Subtype.val (torusFirstTreesPlanarSourceEquiv.symm_apply_apply e)
      have hOrbit : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge u) = f.val := by rw [hEdge, hq]
      have hsmall : (rgPlanarPatternSize (firstSourceFreePattern u) : ℝ) <
          (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) := by
        rw [firstSourceFreePattern_size, Nat.cast_one, ← div_eq_inv_mul]
        exact (lt_div_iff₀ (by positivity [F.shapeConstant_pos])).2 (by simpa using hN)
      have hdet := lastMode_movingVacuum_canonicalPatch_det_norm F hT L (packing w)
        (firstSourceFreePattern u, false) (hj ()) hsmall w y hy.1 hy.2.1 hy.2.2
      have hunit : selectedPatchMatrix (patch ()) w = 1 :=
        firstTreeCanonicalInputData_thin_matrix L (packing w) (firstSourceFreePattern u) w
      have hDetP : (selectedPatchMatrix (patch ()) w).det = 1 := by rw [hunit, Matrix.det_one]
      have hDetT : (K ()).det ≠ 0 := by
        change ‖(K ()).det‖ = ‖(selectedPatchMatrix (patch ()) w).det‖ at hdet
        exact norm_pos_iff.mp (by rw [hdet, hDetP, norm_one]; exact one_pos)
      refine ⟨fun b => by cases b; exact ⟨fun _ => hDetT, fun _ => by rw [hDetP]; exact one_ne_zero⟩, ?_⟩
      let _ : Unique (HmsosSampledUVLabel (.inr e)) := inferInstanceAs (Unique Unit)
      rw [Fintype.sum_unique]
      have hBound := hfree F hT hN L (packing w) u (hj ()) w y hy.1 hy.2.1 hy.2.2
        (saturated f.val) ρ (hSat _)
      -- The quotient edge has the same signed bare coefficient.
      have hCoef : bare () = rgBerezinEdgeCoefficient T w y f.val := by
        change rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge u) = _
        rw [← hOrbit]
        rfl
      change ENNReal.ofReal (‖Complex.exp (saturated f.val) - 1‖ *
        lastMode_movingVacuumNodeBudget (patch ()) (bare ()) (K ()).det c₀ B reserve) ≤
        ENNReal.ofReal (Rfree ^ 2) * ENNReal.ofReal
          ‖rgBerezinEdgeCoefficient T w y f.val * (Complex.exp (ρ : ℂ) - 1)‖
      rw [hCoef]
      dsimp only at hBound
      rw [hOrbit] at hBound
      exact hBound

/-- The finite selector's flow weight pays the pinned row and exterior
guards at probe radius one. These parameters are common to every support
and torus of the selected compact first step. -/
theorem hmsosSampledUVPinnedChartReserves_of_framedWeights
    (Cf : FirstStepFamilyConstants) {p s₀ κ a₀ : ℝ}
    (hp : 0 < p) (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ 1) (hκ : 0 ≤ κ) (ha₀ : 0 < a₀)
    (hRow : 16 * κ * Real.sqrt s₀ ≤ Cf.rowExponent)
    (hExt : 16 * κ * Real.sqrt s₀ ≤ Cf.externalExponent)
    (hPressure : 384 * κ ≤ p) :
    let cD := κ * Real.sqrt s₀
    let ε := p / 128
    ∃ s η : ℝ, 0 < s ∧ s ≤ a₀ ∧ 0 < η ∧
      2 * (s + cD) ≤ Cf.rowExponent ∧ 2 * cD ≤ Cf.externalExponent ∧
      ∀ ρ ≤ p / 64, (2 * s + η + 2 * cD + 2 * ε) + ρ ≤ p / 16 := by
  intro cD ε
  let s := min a₀ (min (Cf.rowExponent / 4) (p / 128))
  have hs : 0 < s := lt_min ha₀ (lt_min (by positivity [Cf.rowExponent_pos]) (by positivity))
  have hsRow : s ≤ Cf.rowExponent / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hsPressure : s ≤ p / 128 := (min_le_right _ _).trans (min_le_right _ _)
  have hcD₀ : 0 ≤ cD := mul_nonneg hκ (Real.sqrt_nonneg _)
  have hsqrt : Real.sqrt s₀ ≤ 1 := Real.sqrt_le_one.mpr hs₁
  have hcD : cD ≤ κ := mul_le_of_le_one_right hκ hsqrt
  have hRow' : 16 * cD ≤ Cf.rowExponent := by simpa only [cD, mul_assoc] using hRow
  have hExt' : 16 * cD ≤ Cf.externalExponent := by simpa only [cD, mul_assoc] using hExt
  refine ⟨s, ε, hs, min_le_left _ _, by positivity [show ε = p / 128 from rfl], ?_, ?_, ?_⟩
  · linarith only [hsRow, hRow', Cf.rowExponent_pos]
  · linarith only [hExt', hcD₀]
  · intro ρ hρ
    dsimp only [ε]
    linarith only [hρ, hcD, hPressure, hsPressure, hp]

end TiltedIsing.Impl.Transfer

end

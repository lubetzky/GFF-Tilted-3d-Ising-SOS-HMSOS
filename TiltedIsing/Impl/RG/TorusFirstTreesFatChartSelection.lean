-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesFatChartEnvelope
public import TiltedIsing.Impl.RG.TorusFirstStepCutoffNonvacuity
import Mathlib.Tactic

/-! # The negative exponent for the selected actual fat torus chart

Choose the fast/slow scale before the entropy tolerance, then select the
actual torus entropy patches at sufficiently large inverse temperature
and torus scale (Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]; the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section
namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge Dimers
open scoped Topology

/-- For every nonzero actual fat scalar the selected torus patch
determinant and balanced chart costs give the negative pressure
margin. The extra hypotheses are exactly the external inputs
used to obtain the entropy patches. -/
theorem torusFirstTrees_actualFatChartMargin_indexed_radius_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) (dcap : ℝ) (hdcap : 0 < dcap) :
    ∃ (cutoff : TorusFirstStepCutoff) (a ρ₀ u Cg : ℝ),
      cutoff.cutoff.weights = w ∧ cutoff.profile = firstParametersProfile ∧ 0 < a ∧ 0 < ρ₀ ∧ 0 < u ∧ 0 < Cg ∧
      6 * cutoff.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖ ∧ cutoff.cutoff.d.1 ≤ dcap ∧
      (∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ), (∀ v, ‖τ v‖ = 1) →
        ∃ W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff Γ τ Cg u W B) ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange,
        ∃ N₀ : ℕ, ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ P : RGTorusPattern T, C.torusFatPart T hT P ≠ 0 →
            ∃ x z : ℝ, ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
              ∃ (hB : Set.range S.black =
                  ((torusEntropyPatches_cutOpenSelectedPattern T x z P).black : Set HexCoord))
                (hW : Set.range S.white =
                  ((torusEntropyPatches_cutOpenSelectedPattern T x z P).white : Set HexCoord)),
                n = P.1.card ∧
                (∀ p : Fin t, ∃ V : Finset HexCoord,
                  Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
                    ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
                      (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
                  ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) ∧
                (∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                  (rgTorusPatchMatrix (torusEntropyPatches_quotientPatchSupport T x z P S hB hW)
                    (torusEntropyPatches_actualBerezinPatchKernel T w y)).det ≠ 0) ∧
                ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                ∀ (A : RGTorusEdgeOrbit T → ℂ), (∀ e, ‖A e‖ ≤ ρ₀) →
                ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
                  (τ : AddChar (ℤ × ℤ) ℂ), (∀ v, ‖τ v‖ = 1) →
                  ∀ W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff Γ τ Cg u W B →
                    let ST := torusEntropyPatches_quotientPatchSupport T x z P S hB hW
                    let det := (rgTorusPatchMatrix ST
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
                    let coef := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P *
                      rgTorusPatternSourceMultiplier P A
                    torusFirstTrees_fatChartEnvelope cutoff.cutoff Γ τ cutoff.profile
                      cutoff.cutoff.d.1 a c S coef det W B ≤
                      Real.exp ((-freeDimerPressure w / 4) * (2 * n)) := by
  let p := freeDimerPressure w
  have hp : 0 < p := (fatPatternPositivePressure w).2
  let ζ := firstParametersProfile
  obtain ⟨Ce, ce, hCe, hce, hbound⟩ :=
    torusFirstTrees_fatChartEnvelope_le_of_gram_and_gain w ζ c hc
  let u := Real.sqrt (p / 16)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu₂ : u ^ 2 = p / 16 := Real.sq_sqrt (by positivity)
  let r := p / (32 * (Ce + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  let d := min (min (torusFirstStepSourceCutoffRadius w) (r ^ 2)) dcap
  have hangle := (liquidRootAngles_mem_Ioo w).1.1
  have hboundary := firstIntegrationBoundaryScale_pos w
  have hd : 0 < d := by
    unfold d torusFirstStepSourceCutoffRadius
    exact lt_min (lt_min (lt_min (lt_min (by positivity) (by positivity)) (by norm_num))
      (by positivity)) hdcap
  have hdmax : d ≤ torusFirstStepSourceCutoffRadius w := (min_le_left _ _).trans (min_le_left _ _)
  have hdangle : d ≤ liquidRootAngle₁ w / 4 := by
    refine hdmax.trans ((min_le_left _ _).trans ((min_le_left _ _).trans ?_))
    linarith
  have hdboundary : d ≤ firstIntegrationBoundaryScale w / 4 := by
    exact hdmax.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hdhalf : d ≤ 1 / 2 := hdmax.trans (min_le_right _ _)
  let cut := firstParametersCutoff w d hd hdangle
  let cutoff : TorusFirstStepCutoff :=
    ⟨cut, ζ, firstParametersCutoff_usesProfile w d hd hdangle, by
      change d < firstIntegrationBoundaryScale w
      linarith,
      by
        change 2 * d < firstIntegrationBoundaryScale w
        linarith,
      hdhalf⟩
  have hsd : Real.sqrt d ≤ r :=
    (Real.sqrt_le_iff).mpr ⟨hr.le, (min_le_left _ _).trans (min_le_right _ _)⟩
  have hsmall : Ce * Real.sqrt d ≤ p / 32 := by
    calc
      _ ≤ Ce * r := mul_le_mul_of_nonneg_left hsd hCe
      _ ≤ (Ce + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ = _ := by dsimp [r]; field_simp
  let a := min (1/2) (ce * Real.sqrt d / 4)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha₁ : a ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have had : a < ce * Real.sqrt d / 2 := by
    have hm : a ≤ ce * Real.sqrt d / 4 := min_le_right _ _
    linarith [mul_pos hce (Real.sqrt_pos.mpr hd)]
  obtain ⟨Cg, hCg, hgram⟩ := torusFirstStep_torusCorrectGram_node cut
  let Astar := 1 + Cg/u + Ce/Real.sqrt d
  let η := p / (16 * (1 + |Real.log Astar|))
  have hη : 0 < η := by dsimp [η]; positivity
  let ρ₀ := p / 32
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  have hloss : η * (1/2 + Real.log Astar) ≤ p/16 := by
    calc
      _ ≤ η * (1 + |Real.log Astar|) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (Real.log Astar)]) hη.le
      _ = _ := by dsimp [η]; field_simp
  refine ⟨cutoff, a, ρ₀, u, Cg, rfl, rfl, ha, hρ₀, hu, hCg, ?_, min_le_right _ _, ?_, ?_⟩
  · change 6 * d < ‖liquidRootPlus w - liquidRootMinus w‖
    have h := norm_fst_le (liquidRootPlus w - liquidRootMinus w)
    change ‖liquidRootAngle₁ w - (-liquidRootAngle₁ w)‖ ≤ _ at h
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h
    linarith
  · intro Γ inst τ hτ
    obtain ⟨W, B, hrep, _⟩ := hgram Γ τ hτ u hu
    exact ⟨W, B, hrep⟩
  filter_upwards [torusFirstTrees_actualFatPatchSelection_indexed_of_externalInputs
    family hparity hexistence w η hη, (tendsto_order.1 family.epsilon_tendsto_zero).2 _ hρ₀]
    with β hpatch hε
  intro D hβ
  obtain ⟨N₀, hselect⟩ := hpatch hβ
  refine ⟨N₀, ?_⟩
  intro ξ hξ C T hT hN P hP
  obtain ⟨x, z, n, t, S, ST, hn, hB, hW, rfl, hcharts, _, hdual, htransform⟩ :=
    hselect ξ hξ C T hT hN P hP
  refine ⟨x, z, n, t, S, hB, hW, hn, hcharts, ?_, ?_⟩
  · intro y hy0 hy1 hy2
    exact norm_pos_iff.mp ((Real.exp_pos _).trans_le (htransform y hy0 hy1 hy2).1)
  intro y hy0 hy1 hy2 A hA Γ inst τ hτ W B hrep
  dsimp only
  let ε := (D.epsilon β + ρ₀) / 2
  have hcount : (Fintype.card S.dual.Residual : ℝ) ≤ η * (2 * n) := by
    rw [← hn] at hdual
    nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)]
  have hy : ∀ j, ‖y j‖ = 1 := by
    intro j
    fin_cases j
    · simpa [hy0]
    · exact hy1
    · exact hy2
  have hterm :
      ‖rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P‖ ≤
        Real.exp (D.epsilon β * (n : ℝ)) := by
    rw [rgTorusLabelledFatCoefficient, norm_mul]
    have hp := C.torus_fat_bound T hT P
    have hprod := rgBerezinPatternEdgeProduct_norm_le_one w y hy P
    apply (mul_le_mul (show ‖((C.torusFatPart T hT P : ℝ) : ℂ)‖ ≤
        D.torusFatEnvelope β ξ T hT P by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hp) hprod (norm_nonneg _)
      ((D.torus_envelopes_nonneg β hβ ξ hξ T hT P).2)).trans
    simpa [hn, rgTorusPatternSize] using D.torus_fat_envelope β hβ ξ hξ T hT P
  have hs := rgTorusPatternSourceMultiplier_norm_le P A P.1 ρ₀
    (fun e _ => hA e) (fun _ he hne => (hne he).elim)
  rw [Finset.inter_self, ← hn] at hs
  have hcoeff : ‖rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P *
      rgTorusPatternSourceMultiplier P A‖ ≤ Real.exp (ε * (2 * n)) := by
    rw [norm_mul, show ε * (2 * n) = D.epsilon β * n + ρ₀ * n by dsimp [ε]; ring,
      Real.exp_add]
    exact mul_le_mul hterm hs (norm_nonneg _) (Real.exp_pos _).le
  have hdet := (htransform y hy0 hy1 hy2).1
  rw [← hn] at hdet
  apply (hbound cut rfl Cg u hCg hu d a hd hdhalf ha.le ha₁ had Γ τ hτ W B hrep
    n t S p η ε _ _ hcount hcoeff hdet).trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he : ε ≤ p / 32 := by dsimp [ε, ρ₀] at *; linarith
  change -(p - η)/2 + ε + (u^2/2 + Ce * Real.sqrt d) + η * Real.log Astar ≤ -p/4
  nlinarith

/-- The fat chart margin with the cutoff radius left free below `1`
(the radius-capped form with cap `1`, its cap conjunct dropped). -/
theorem torusFirstTrees_actualFatChartMargin_indexed_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (cutoff : TorusFirstStepCutoff) (a ρ₀ u Cg : ℝ),
      cutoff.cutoff.weights = w ∧ cutoff.profile = firstParametersProfile ∧ 0 < a ∧ 0 < ρ₀ ∧ 0 < u ∧ 0 < Cg ∧
      6 * cutoff.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖ ∧
      (∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ), (∀ v, ‖τ v‖ = 1) →
        ∃ W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff Γ τ Cg u W B) ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange,
        ∃ N₀ : ℕ, ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ P : RGTorusPattern T, C.torusFatPart T hT P ≠ 0 →
            ∃ x z : ℝ, ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
              ∃ (hB : Set.range S.black =
                  ((torusEntropyPatches_cutOpenSelectedPattern T x z P).black : Set HexCoord))
                (hW : Set.range S.white =
                  ((torusEntropyPatches_cutOpenSelectedPattern T x z P).white : Set HexCoord)),
                n = P.1.card ∧
                (∀ p : Fin t, ∃ V : Finset HexCoord,
                  Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
                    ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
                      (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
                  ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) ∧
                (∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                  (rgTorusPatchMatrix (torusEntropyPatches_quotientPatchSupport T x z P S hB hW)
                    (torusEntropyPatches_actualBerezinPatchKernel T w y)).det ≠ 0) ∧
                ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                ∀ (A : RGTorusEdgeOrbit T → ℂ), (∀ e, ‖A e‖ ≤ ρ₀) →
                ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
                  (τ : AddChar (ℤ × ℤ) ℂ), (∀ v, ‖τ v‖ = 1) →
                  ∀ W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff Γ τ Cg u W B →
                    let ST := torusEntropyPatches_quotientPatchSupport T x z P S hB hW
                    let det := (rgTorusPatchMatrix ST
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
                    let coef := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P *
                      rgTorusPatternSourceMultiplier P A
                    torusFirstTrees_fatChartEnvelope cutoff.cutoff Γ τ cutoff.profile
                      cutoff.cutoff.d.1 a c S coef det W B ≤
                      Real.exp ((-freeDimerPressure w / 4) * (2 * n)) := by
  obtain ⟨cutoff, a, ρ₀, u, Cg, hw, hprofile, ha, hρ₀, hu, hCg, hsep, _, hgram, hh⟩ :=
    torusFirstTrees_actualFatChartMargin_indexed_radius_of_externalInputs family hparity
      hexistence w c hc 1 one_pos
  exact ⟨cutoff, a, ρ₀, u, Cg, hw, hprofile, ha, hρ₀, hu, hCg, hsep, hgram, hh⟩

/-- Specialize to a constant admissible family. -/
theorem torusFirstTrees_actualFatChartMargin_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (cutoff : TorusFirstStepCutoff) (a ρ₀ u Cg : ℝ),
      cutoff.cutoff.weights = w ∧ cutoff.profile = firstParametersProfile ∧ 0 < a ∧ 0 < ρ₀ ∧ 0 < u ∧ 0 < Cg ∧
      6 * cutoff.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖ ∧
      (∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ), (∀ v, ‖τ v‖ = 1) →
        ∃ W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff Γ τ Cg u W B) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
        ∃ N₀ : ℕ, ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ P : RGTorusPattern T, C.torusFatPart T hT P ≠ 0 →
            ∃ x z : ℝ, ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
              ∃ (hB : Set.range S.black =
                  ((torusEntropyPatches_cutOpenSelectedPattern T x z P).black : Set HexCoord))
                (hW : Set.range S.white =
                  ((torusEntropyPatches_cutOpenSelectedPattern T x z P).white : Set HexCoord)),
                n = P.1.card ∧
                (∀ p : Fin t, ∃ V : Finset HexCoord,
                  Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
                    ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
                      (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
                  ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) ∧
                (∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                  (rgTorusPatchMatrix (torusEntropyPatches_quotientPatchSupport T x z P S hB hW)
                    (torusEntropyPatches_actualBerezinPatchKernel T w y)).det ≠ 0) ∧
                ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                ∀ (A : RGTorusEdgeOrbit T → ℂ), (∀ e, ‖A e‖ ≤ ρ₀) →
                ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
                  (τ : AddChar (ℤ × ℤ) ℂ), (∀ v, ‖τ v‖ = 1) →
                  ∀ W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff Γ τ Cg u W B →
                    let ST := torusEntropyPatches_quotientPatchSupport T x z P S hB hW
                    let det := (rgTorusPatchMatrix ST
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
                    let coef := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P *
                      rgTorusPatternSourceMultiplier P A
                    torusFirstTrees_fatChartEnvelope cutoff.cutoff Γ τ cutoff.profile
                      cutoff.cutoff.d.1 a c S coef det W B ≤
                      Real.exp ((-freeDimerPressure w / 4) * (2 * n)) :=
  torusFirstTrees_actualFatChartMargin_indexed_of_externalInputs (TemperatureIndexedFamily.constant D)
    hparity hexistence w c hc

end TiltedIsing.Impl.RG

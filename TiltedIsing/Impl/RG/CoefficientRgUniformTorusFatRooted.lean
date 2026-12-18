-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformTorusFatCharts
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTupleActivity
import TiltedIsing.Impl.RG.TorusFirstTreesFatRootedBound

/-! # Compact-uniform rooted estimates for the moving torus fat activity -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Dimers
open scoped Classical ENNReal Topology

/-- The moving torus fat term has a common rooted exponential reserve on the physical
charts (the proof of Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). The common pressure lower
bound controls the constants, while the coefficient and matrix retain the actual weight. -/
theorem coefficientRgMovingSupportFatRootedSum_uniform_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (W : CoefficientRgCompactLiquidWeightSet) (C : FirstStepFamilyConstants)
    (P₀ c s q : ℝ) (hP₀ : 0 < P₀) (hc : 0 ≤ c)
    (hpressure : ∀ w ∈ W.weights, P₀ ≤ freeDimerPressure w)
    (hmargin : c * Real.exp q * C.externalMass * Real.sqrt C.scale ≤ P₀ / 32)
    (hgeometry : 6*s ≤ P₀ / 16) :
    ∃ u ρ L : ℝ, 0 < u ∧ 0 < ρ ∧ 0 < L ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (w : LiquidHoneycombWeights) (hw : w ∈ W.weights) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (split : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
        ∃ ch : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P,
        ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ (A : RGTorusEdgeOrbit T → ℂ), (∀ e, ‖A e‖ ≤ ρ) →
          (∀ P, ((ch P).patchMatrix w y).det ≠ 0) ∧
          ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
            let activity (P : RGTorusPattern T) := torusFirstTreesMovingSupportActivity (ch P).selected
              C u (c / Real.sqrt C.scale) (c * Real.sqrt C.scale) q
              (2*s*(3*(rgTorusPatternSupport P).card))
              (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT split w y P * rgTorusPatternSourceMultiplier P A)
              ((ch P).patchMatrix w y).det
            (∑' P, if root ∈ rgTorusPatternSupport P then
              activity P * TiltedIsing.Impl.rootedTreeExpWeight
                (ENNReal.ofReal (P₀ / 16)) (rgTorusPatternSupport P) else 0) ≤
              ENNReal.ofReal (L * Real.exp (-(3 * P₀ / 32) * D.fatSize β)) := by
  classical
  let u := Real.sqrt (P₀ / 16)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu₂ : u ^ 2 = P₀ / 16 := Real.sq_sqrt (by positivity)
  let B := 1 + 3 * (C.rowMass / u) +
    (c * Real.exp q) * (3 * Real.exp C.externalExponent * C.externalMass) / Real.sqrt C.scale
  let η := P₀ / (16 * (1 + |Real.log B|))
  have hη : 0 < η := by dsimp [η]; positivity
  have hloss : η * (1/2 + Real.log B) ≤ P₀ / 16 := calc
    _ ≤ η * (1 + |Real.log B|) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (Real.log B)]) hη.le
    _ = _ := by dsimp [η]; field_simp
  let ρ := P₀ / 32
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨L, hL, hroot⟩ := torusFirstTrees_fatRootedSum_expBound_indexed_of_sizeEnvelope
    family (P₀ / 2) (P₀ / 16) (by positivity) (by positivity) (by linarith)
  refine ⟨u, ρ, L, hu, hρ, hL, ?_⟩
  filter_upwards [coefficientRgTorusFatCharts_uniform_of_externalInputs family
      hexistence hparity η hη, hroot,
      (tendsto_order.1 family.epsilon_tendsto_zero).2 _ hρ] with β hpatch hroot hε
  intro D hβ
  obtain ⟨N₁, hpatch⟩ := hpatch hβ
  obtain ⟨N₂, hroot⟩ := hroot hβ
  refine ⟨max N₁ N₂, ?_⟩
  intro w hw ξ hξ split T hT hN
  choose select hres hdual hgain using
    hpatch w ξ hξ split T hT ((le_max_left _ _).trans hN)
  let nn (P : RGTorusPattern T) (hp : split.torusFatPart T hT P ≠ 0) := (select P hp).n
  let SS (P : RGTorusPattern T) (hp : split.torusFatPart T hT P ≠ 0) := (select P hp).selected
  have hsize (P : RGTorusPattern T) (hp : split.torusFatPart T hT P ≠ 0) :
      nn P hp = P.val.card := (select P hp).size_eq
  let ch (P : RGTorusPattern T) :=
    if hp : split.torusFatPart T hT P ≠ 0 then select P hp else TorusFirstTreesInputChart.ordinary P
  refine ⟨ch, ?_⟩
  intro y hy₀ hy₁ hy₂ A hA
  have hdet (P : RGTorusPattern T) (hp : split.torusFatPart T hT P ≠ 0) :
      Real.exp ((P₀ - η) * (select P hp).n) ≤ ‖((select P hp).patchMatrix w y).det‖ := by
    have hh := hgain P hp y hy₀ hy₁ hy₂
    rw [← hsize P hp] at hh
    refine (Real.exp_le_exp.mpr ?_).trans hh
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hpressure w hw) η) (by positivity)
  constructor
  · intro P
    by_cases hp : split.torusFatPart T hT P ≠ 0
    · rw [show ch P = select P hp from dite_eq_left hp]
      exact norm_pos_iff.mp ((Real.exp_pos _).trans_le (hdet P hp))
    · rw [show ch P = TorusFirstTreesInputChart.ordinary P from dite_eq_right hp,
        TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
      exact one_ne_zero
  intro root activity
  have hy (i : Fin 3) : ‖y i‖ = 1 := by
    fin_cases i
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  let ε := (D.epsilon β + ρ) / 2
  have hsmallε : ε ≤ P₀ / 32 := by dsimp [ε, ρ] at *; linarith
  have hexp : -(P₀ - η) / 2 + ε + (u ^ 2 / 2 + c * Real.exp q * C.externalMass * Real.sqrt C.scale) +
      η * Real.log B + 6*s ≤ -P₀ / 4 := by
    change _ ≤ P₀ / 32 at hmargin
    change _ ≤ P₀ / 16 at hgeometry
    rw [hu₂]
    linarith only [hloss, hsmallε, hmargin, hgeometry, hP₀]
  let coeff (P : RGTorusPattern T) :=
    rgTorusLabelledFatCoefficient D β hβ ξ hξ hT split w y P * rgTorusPatternSourceMultiplier P A
  have hcoef (P : RGTorusPattern T) (hp : split.torusFatPart T hT P ≠ 0) :
      ‖coeff P‖ ≤ Real.exp (ε * (2 * nn P hp)) := by
    have hterm : ‖rgTorusLabelledFatCoefficient D β hβ ξ hξ hT split w y P‖ ≤
        Real.exp (D.epsilon β * nn P hp) := by
      rw [rgTorusLabelledFatCoefficient, norm_mul]
      have hpart : ‖((split.torusFatPart T hT P : ℝ) : ℂ)‖ ≤ D.torusFatEnvelope β ξ T hT P := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using split.torus_fat_bound T hT P
      apply (mul_le_mul hpart (rgBerezinPatternEdgeProduct_norm_le_one w y hy P)
        (norm_nonneg _) ((D.torus_envelopes_nonneg β hβ ξ hξ T hT P).2)).trans
      simpa [hsize P hp, rgTorusPatternSize] using D.torus_fat_envelope β hβ ξ hξ T hT P
    have hs := rgTorusPatternSourceMultiplier_norm_le P A P.val ρ
      (fun e _ => hA e) (fun _ he hne => (hne he).elim)
    rw [Finset.inter_self, ← hsize P hp] at hs
    unfold coeff
    rw [norm_mul, show ε * (2 * nn P hp) = D.epsilon β * nn P hp + ρ * nn P hp by
      dsimp [ε]; ring, Real.exp_add]
    exact mul_le_mul hterm hs (norm_nonneg _) (Real.exp_pos _).le
  have hzero (P : RGTorusPattern T) (hp : split.torusFatPart T hT P = 0) : activity P = 0 := by
    simp [activity, torusFirstTreesMovingSupportActivity, rgTorusLabelledFatCoefficient, hp]
  have hactivity (P : RGTorusPattern T) :
      activity P ≤ ENNReal.ofReal (Real.exp (-(P₀ / 2) * rgTorusPatternSize P)) := by
    by_cases hp : split.torusFatPart T hT P = 0
    · rw [hzero P hp]
      exact bot_le
    have hcount : (Fintype.card (SS P hp).dual.Residual : ℝ) ≤ η * (2 * nn P hp) := by
      have hh := hdual P hp
      rw [← hsize P hp] at hh
      nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) (nn P hp))]
    have hcard : ((rgTorusPatternSupport P).card : ℝ) = 2 * nn P hp := by
      rw [rgTorusPatternSupport_card, rgTorusPatternSize, ← hsize P hp]
      push_cast
      ring
    unfold activity
    rw [show ch P = select P hp from dite_eq_left hp]
    apply (torusFirstTrees_movingSupportActivity_le_of_fat (SS P hp) C u hu c hc q _ P₀ η ε
      (coeff P) ((select P hp).patchMatrix w y).det hcount (hcoef P hp) (hdet P hp)).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hcard]
    calc
      _ = (-(P₀ - η) / 2 + ε + (u ^ 2 / 2 + c * Real.exp q * C.externalMass * Real.sqrt C.scale) +
          η * Real.log B + 6*s) * (2 * nn P hp) := by dsimp [B]; ring
      _ ≤ (-P₀ / 4) * (2 * nn P hp) := mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = _ := by rw [hsize P hp, rgTorusPatternSize]; ring
  have hh := hroot ξ hξ split T hT ((le_max_right _ _).trans hN) activity hzero hactivity root
  have hrate : -(P₀ / 2 - 2 * (P₀ / 16)) / 4 = -(3 * P₀ / 32) := by ring
  rw [hrate] at hh
  exact hh


end TiltedIsing.Impl.RG

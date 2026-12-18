-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.Reference.PositionShellPlacement
import all TiltedIsing.Impl.RG.SelectedFiniteWindowConnectedScalar
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
public import TiltedIsing.Impl.RG.FiniteWindowStagedRootFrame

/-! # Signed pairing of a placed history in the root frame -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Pair a connected row with the retained coordinates in their original placement.
The signed contraction density uses the shell covariance at the incoming ratio. -/
theorem stagedRootFrameConnectedHistory_pair_eq_integral
    {X V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V] {q n m : ℕ}
    (w : Window) (g : ℝ) (j : ℕ)
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (A : GaussianOccurrenceFamily V (q+q+n)) (S : Finset (ForestPair V))
    (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (χ ψ : Fin q → Bool)
    (d e : Fin q → List (Fin 2)) (factor : ℂ) (anchor : Fin n ⊕ Fin m)
    (black white : X × (Fin S.toList.length → ℝ × ℝ) → Fin q → ℝ × ℝ)
    (hb : Measurable black) (hw : Measurable white)
    (x : X × (Fin S.toList.length → ℝ × ℝ) → (Fin n ⊕ Fin m) → ℝ × ℝ)
    (hx : Measurable x) (F : ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (hF : Measurable F) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    let T := packet7InitialRadius w.D / 2 * w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let ν := G.translations S.toList.length
    let ρ p := factor * nativePositionHistoryDensity A
      (G.covariance χ ψ (black p) (white p) d e) S H
    let row := nativePositionConnectedHistoryRow (stagedRootFrameGeometry G)
      A S H χ ψ d e anchor black white x μ factor
    IsFiniteMeasure row.variation ∧
      (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; row]) =
        ∫ᵛ y, (∫ t, F (x (y,t)) * ρ (y,t) ∂ν) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro T G ν ρ row
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : IsFiniteMeasure ν := finiteWindowTranslations_finite w g j _
  let cov (y : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) := G.covariance χ ψ y.1 y.2 d e
  obtain ⟨hCov, K, hK, hIn⟩ :=
    selectedTorusGeometryAtRatio_covariance_continuous_bounded w.D w.L (zAt w g j) j χ ψ d e
  let xy (p : X × (Fin S.toList.length → ℝ × ℝ)) := cov (black p, white p)
  let density (M : Matrix (Fin q) (Fin q) ℂ) := factor * nativePositionHistoryDensity A M S H
  have hxy : Measurable xy := hCov.measurable.comp (hb.prodMk hw)
  have hd : Continuous density := (continuous_nativePositionHistoryDensity A S hS H).const_mul factor
  have hdI := finiteWindowHistoryDensity_integrable (μ.variation.prod ν) xy hxy density hd K hK
    (fun p => hIn (black p, white p))
  have hρ : Measurable ρ := hd.measurable.comp hxy
  have hρI : Integrable ρ (μ.variation.prod ν) := hdI
  have hSpec := pinnedHistoryPushforward_spec μ ν ρ hρ hρI x hx
  have hRow : row = pinnedHistoryPushforward μ ν ρ x := by
    dsimp only [row, nativePositionConnectedHistoryRow, stagedRootFrameGeometry, ρ, density]
    simp only [one_mul, ν]
  rw [hRow]
  exact ⟨hSpec.1, hSpec.2.2 F hF C hC⟩

/-- Pair the concrete placed row with a bounded test. The retained field
and source slots are read in their existing order. -/
theorem stagedRootFramePlacedHistory_pair_eq_iteratedIntegral
    {r q n m : ℕ} {f src : Fin (r+1) → ℕ}
    (w : Window) (g : ℝ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin m → Σ i, Fin (src i)) (anchor : Fin n ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (F : ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    let T := packet7InitialRadius w.D / 2 * w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let ν := G.translations H.1.val.toList.length
    let μ := referenceUV_coefficientProduct U
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let X := Fin H.1.val.toList.length → ℝ × ℝ
    let z (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
    let pos (p : Y × X) (l : Σ i, Fin (f i)) := z p l.1 (.inl l.2)
    let b (i : Fin q) := pick (.inl i)
    let e (i : Fin q) := pick (.inr (.inl i))
    let x (p : Y × X) : (Fin n ⊕ Fin m) → ℝ × ℝ :=
      Sum.elim (fun i => pos p (pick (.inr (.inr i))))
        (fun i => z p (keep i).1 (.inr (keep i).2))
    let M (p : Y × X) := G.covariance χ ψ (fun i => pos p (b i)) (fun i => pos p (e i))
      (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2)
    let V := nativePositionPlacedHistoryRow (stagedRootFrameGeometry G)
      A pick H root χ ψ dirs keep anchor U factor
    IsFiniteMeasure V.variation ∧
      (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; V]) =
        ∫ᵛ y, (∫ t, F (x (y,t)) * (factor *
          nativePositionHistoryDensity A (M (y,t)) H.1.val H.2.val) ∂ν)
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro T G ν μ Y X z pos b e x M V
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  have hz : Measurable z := nativePositionHistoryPlacement_measurable A pick H root
  have hslot (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin (src i)) :
      Measurable (fun p => z p i l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply i).comp hz)
  have hp (l : Σ i, Fin (f i)) : Measurable (fun p => pos p l) := hslot l.1 (.inl l.2)
  have hx : Measurable x := Measurable.of_eval fun slot => by
    cases slot with
    | inl i => exact hp (pick (.inr (.inr i)))
    | inr i => exact hslot (keep i).1 (.inr (keep i).2)
  exact stagedRootFrameConnectedHistory_pair_eq_integral w g j μ A H.1.val H.1.property H.2.val
    χ ψ (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2) factor anchor
    (fun p i => pos p (b i)) (fun p i => pos p (e i))
    (Measurable.of_eval fun i => hp (b i)) (Measurable.of_eval fun i => hp (e i))
    x hx F hF C hC

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

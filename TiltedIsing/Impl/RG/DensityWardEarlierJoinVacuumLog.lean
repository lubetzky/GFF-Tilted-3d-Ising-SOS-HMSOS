-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackRead
public import TiltedIsing.Impl.RG.WardVacuumLogFromRows
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackRead
public import TiltedIsing.Impl.RG.DensityTransferHistoryRouting
import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock WardMerger

private theorem earlierJoin_rooted_ordinaryWord_eq (w : Window) (row : NativeEarlierJoinWord 0) :
    let D := w.D
    let L := w.L
    let T := packet7InitialRadius D / 2 * L
    let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) w.pos⟩
    rootedJetWord D L row.colors row.dirs (referenceUV_restoreCoefficient T row.measure) =
      earlierJoinEval w Fin.elim0 row := by
  intro D L T hT
  let : Fact (0 < T) := hT
  rw [rootedJetWord_restoreCoefficient]
  exact (finiteWindowTransferWord_zeroTransfer_eq_paired w row.colors row.dirs row.measure).symm

private theorem ordinaryRootedHasSum {I : Type} (f g : I → ℂ) (x : ℂ)
    (h : HasSum f x) (he : ∀ a, g a = f a) :
    Summable (fun a => ‖g a‖) ∧ HasSum g x :=
  let h' := h.congr_fun he
  ⟨h'.summable.norm, h'⟩

/-- In the ordinary sector the transfer word restores the rooted
vacuum word. The unconditional complex coordinate sums then give the
absolute coordinate sums used by the logarithm. -/
theorem earlierJoinOrdinaryRows_of_maskedWordRead
    (w : Window) (j : ℕ) {I : Type} (row : I → NativeEarlierJoinWord 0)
    (κ ρ θ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hθ : 0 < θ) :
    let D := w.D
    let L := w.L
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let Q := nativeReceivingLowModeProjection c L j
    let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) w.pos⟩
    let : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two j)) Fact.out⟩
    ∀ X : Alg (irDim c L),
    ENNReal.ofReal θ * nativeEarlierJoinFamilyMass row T κ ρ R ≤ (2 : ℝ≥0∞)⁻¹ →
    (∀ u, HasSum (fun a => (basis _).coord u (Q (earlierJoinEval w Fin.elim0 (row a))))
      ((basis _).coord u (Q X))) →
    let Y (a : I) := rootedJetWord D L (row a).colors (row a).dirs
      (referenceUV_restoreCoefficient T (row a).measure)
    (∀ a, IsFiniteMeasure (row a).measure.variation) ∧
      ENNReal.ofReal θ * (∑' a, ordinaryJetMass T κ ρ R R (row a).dirs (row a).measure) ≤ (2 : ℝ≥0∞)⁻¹ ∧
      (∀ u, Summable (fun a => ‖(basis _).coord u (Q (Y a))‖)) ∧
      ∀ u, HasSum (fun a => (basis _).coord u (Q (Y a))) ((basis _).coord u (Q X)) := by
  intro D L c T R Q hT hRT X hSmall hRead Y
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let : Fact (0 < T) := hT
  let : Fact (0 < R*T) := hRT
  have hFinite : nativeEarlierJoinFamilyMass row T κ ρ R < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right
      (hSmall.trans_lt (ENNReal.inv_lt_top.mpr (by norm_num : 0 < (2 : ℝ≥0∞)))).ne
      (ENNReal.ofReal_pos.mpr hθ).ne'
  have hFin (q : I) : IsFiniteMeasure (row q).measure.variation :=
    earlierJoin_finite_variation w row κ ρ R hκ hρ hR hFinite q
  have hActivity : ENNReal.ofReal θ *
      (∑' q, ordinaryJetMass T κ ρ R R (row q).dirs (row q).measure) ≤ (2 : ℝ≥0∞)⁻¹ := by
    simpa only [nativeEarlierJoinFamilyMass, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T),
      nativeJetFamilyMass, nativeJetMass_zeroSources] using hSmall
  have hCoordinate (u : Finset (Fin (4*irDim c L))) :
      Summable (fun q => ‖(basis _).coord u (Q (Y q))‖) ∧
      HasSum (fun q => (basis _).coord u (Q (Y q))) ((basis _).coord u (Q X)) := by
    let f (q : I) := (basis _).coord u (Q (earlierJoinEval w Fin.elim0 (row q)))
    let g (q : I) := (basis _).coord u (Q (Y q))
    refine ordinaryRootedHasSum f g ((basis _).coord u (Q X)) (hRead u) ?_
    intro q
    exact congrArg (fun v : Alg (irDim c L) => (basis _).coord u (Q v))
      (earlierJoin_rooted_ordinaryWord_eq w (row q))
  exact ⟨hFin,hActivity,fun u => (hCoordinate u).1,fun u => (hCoordinate u).2⟩

/-- The very same ordinary words used to propagate a joined birth supply
both vacuum logarithms. Their scalar coordinate reads are unconditionally
summable, hence absolutely summable in the finite-dimensional scalar field. -/
theorem selectedEarlierJoinVacuumLogs_of_ordinaryWordRead
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ θ : ℝ, 1 ≤ Γ ∧ 0 < θ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let w : Window := ⟨D,L,hL,0⟩
      let Q := nativeReceivingLowModeProjection c L j
      let X := p8Exponent D g L j
      let C := nativeReceivingCovariance D g L j
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {I : Type} (row : I → NativeEarlierJoinWord 0) (κ ρ : ℝ), 0 ≤ κ → 16 * Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal θ * nativeEarlierJoinFamilyMass row T κ ρ R ≤ (2 : ℝ≥0∞)⁻¹ →
      (∀ u, HasSum (fun q => (basis _).coord u (Q (earlierJoinEval w Fin.elim0 (row q))))
        ((basis _).coord u (Q X))) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) ∧
      Summable (fun n => ‖firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute X)) n‖) := by
  obtain ⟨Γ, θ, hΓ, hθ, hLog⟩ := selectedWardVacuumLog_of_maskedOrdinaryRows P
  refine ⟨Γ, θ, hΓ, hθ, ?_⟩
  intro i g j L hL D c T R w Q X C hz I row κ ρ hκ hρ hSmall hRead
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
  have hρpos : 0 < ρ := (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρ
  let hT : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let hRT : Fact (0 < R*T) := ⟨mul_pos hR hT.out⟩
  obtain ⟨hFin, hActivity, hAbs, hRootRead⟩ :=
    earlierJoinOrdinaryRows_of_maskedWordRead w j row κ ρ θ hκ hρpos hθ X hSmall hRead
  exact @hLog i g j L hL hz hT hRT κ ρ hκ hρ I (fun q => (row q).degree)
    (fun q => (row q).positive) (fun q => (row q).even) (fun q => (row q).colors)
    (fun q => (row q).dirs) (fun q => (row q).dirs_length) (fun q => (row q).measure)
    hFin hActivity hAbs hRootRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedColourGauge
public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceMarkedMass
import TiltedIsing.Impl.RG.TorusFirstTreesBulkTails
import Mathlib.Tactic

/-! # Centre and restrict the physical projected ultraviolet tuple series -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge
open scoped Classical ENNReal

/-- The physical centered tuple is the difference of the two ordinary
sourced tuple coefficients, with one common connected factorial. -/
theorem hmsosSampledUVProjectedTorusTuple_centered_eq
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    {marks : Finset (RGTorusEdgeOrbit T)}
    (A : RGTorusEdgeOrbit T → ℂ) (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T marks))
    (U : Finset (Fin (2 * d))) :
    let base p := torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
      torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p
    let tuple a := lastModeSampledSourceTuple S cut c out i.2 base a
    (hmsosSampledUVTupleSource i.2 A - hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVProjectedTorusTupleCoefficient D β ξ hT cut.cutoff.weights cut
          S.family S.member y out U (c / Real.sqrt cut.cutoff.d.val) (c * Real.sqrt cut.cutoff.d.val) i =
      (monomialBasis d).coord U (tuple A - tuple 0) / ((i.1 + 1).factorial : ℂ) := by
  intro base tuple
  rw [map_sub]
  change _ = ((monomialBasis d).coord U (lastModeSampledSourceTuple S cut c out i.2 base A) -
    (monomialBasis d).coord U (lastModeSampledSourceTuple S cut c out i.2 base 0)) / _
  unfold lastModeSampledSourceTuple
  rw [lastModeSampled_sourceCumulant_factor S cut c out i.2 base A U,
    lastModeSampled_sourceCumulant_factor S cut c out i.2 base 0 U]
  simp only [hmsosSampledUVTupleSource, hmsosSampledUVProjectedTorusTupleCoefficient, base]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- A reserve on the physical chart activity pays the entire centered
large-tuple mass, in every exterior degree. The input coefficients use
the paired physical chart of the same first integration (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVProjectedTorus_sizeTail_le_of_chartReserve
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff) (c ρ : ℝ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (marks : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ)
    (hA : ∀ e, ‖A e‖ ≤ ρ) (hρ : 0 ≤ ρ) (hsupp : ∀ e ∉ marks, A e = 0)
    (activity : TorusFirstTreesInput T marks → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) → QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hk : ∀ x z, k x z = k z x) (η m : ℝ) (hη : 0 ≤ η) (B : ℝ≥0∞)
    (hroot : ∀ x, firstTreePatternSeries torusFirstTreesInputSupport
      (fun p => ENNReal.ofReal (Real.exp (η * (torusFirstTreesInputSupport p).card)) * activity p) k x ≤ B)
    (large : FirstTreeInputTupleIndex (TorusFirstTreesInput T marks) → Prop)
    (hlarge : ∀ i, large i → m ≤ ∑ j, ((torusFirstTreesInputSupport (i.2 j)).card : ℝ)) :
    let base p := torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
      torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p
    (∀ r (p : Fin (r + 1) → TorusFirstTreesInput T marks),
      (∑ U : Finset (Fin (2 * d)), ENNReal.ofReal
        ‖(monomialBasis d).coord U (lastModeSampledSourceTuple S cut c out p base
          (fun _ => (ρ : ℂ)))‖) ≤ firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p) →
    (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T marks), if large i then
      ∑ U, ENNReal.ofReal ‖(hmsosSampledUVTupleSource i.2 A - hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVProjectedTorusTupleCoefficient D β ξ hT cut.cutoff.weights cut
          S.family S.member y out U (c / Real.sqrt cut.cutoff.d.val) (c * Real.sqrt cut.cutoff.d.val) i‖
      else 0) ≤ ENNReal.ofReal (Real.exp (-η * m)) *
        (B * (2 * (rgTorusEdgeFamilySupport marks).card)) := by
  intro base htuple
  let support := torusFirstTreesInputSupport (T := T) (F := marks)
  let leg₀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
    if x ∈ rgTorusEdgeFamilySupport marks then 1 else 0
  let leg x := 2 * leg₀ x
  have hleg : (∑' x, leg x) = 2 * (rgTorusEdgeFamilySupport marks).card := by
    rw [tsum_eq_sum (s := rgTorusEdgeFamilySupport marks) (by intro x hx; simp [leg, leg₀, hx])]
    simp [leg, leg₀, nsmul_eq_mul, mul_comm]
  rw [← hleg]
  refine le_trans ?_ (torusFirstTrees_sizeTail_le_of_reservedRooted support activity k hk leg η m hη B hroot)
  rw [ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro r
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro p
  by_cases h : large ⟨r, p⟩
  · rw [ite_eq_left h, ite_eq_left (hlarge ⟨r, p⟩ h)]
    have hrow (U : Finset (Fin (2 * d))) :
        (hmsosSampledUVTupleSource p A - hmsosSampledUVTupleSource p 0) *
          hmsosSampledUVProjectedTorusTupleCoefficient D β ξ hT cut.cutoff.weights cut
            S.family S.member y out U (c * (Real.sqrt cut.cutoff.d.val)⁻¹)
            (c * Real.sqrt cut.cutoff.d.val) ⟨r, p⟩ =
          (monomialBasis d).coord U (lastModeSampledSourceTuple S cut c out p base A -
            lastModeSampledSourceTuple S cut c out p base 0) / ((r + 1).factorial : ℂ) :=
      by simpa only [div_eq_mul_inv] using
        hmsosSampledUVProjectedTorusTuple_centered_eq β ξ hT S cut c out A ⟨r, p⟩ U
    change (∑ U, ENNReal.ofReal ‖(hmsosSampledUVTupleSource p A - hmsosSampledUVTupleSource p 0) *
      hmsosSampledUVProjectedTorusTupleCoefficient D β ξ hT cut.cutoff.weights cut S.family S.member
        y out U (c * (Real.sqrt cut.cutoff.d.val)⁻¹) (c * Real.sqrt cut.cutoff.d.val) ⟨r, p⟩‖) ≤ _
    simp only [hrow, norm_div, Complex.norm_natCast,
      ENNReal.ofReal_div_of_pos (show (0 : ℝ) < (r + 1).factorial by positivity),
      ENNReal.ofReal_natCast]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ bot_le
    have hinc := lastModeSampled_sourceTuple_increment_le S cut c ρ out p base A hA hρ hsupp
    refine hinc.trans ?_
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (htuple r p) (show (0 : ℝ≥0∞) ≤ 2 from bot_le))
      (show (0 : ℝ≥0∞) ≤ ∑ j, ∑ x ∈ support (p j), leg₀ x from bot_le)
    refine hh.trans_eq ?_
    dsimp only [leg]
    simp only [← Finset.mul_sum]
    ac_rfl
  · rw [ite_eq_right h]
    exact bot_le

end TiltedIsing.Impl.Transfer

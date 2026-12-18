-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkPacking

/-! # Absolute convergence of the full periodized planar row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The rooted marked size moment gives absolute convergence of the
periodized planar row for every ordered output and every packing.
This supplies the rearrangement used by the reflected ultraviolet
comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBulkRow_summable_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
      freeDimerPressure D.weights / 32) :
    ∀ᶠ β : ℝ in atTop,
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (member : ι) (sites : ℕ ≃ HexCoord)
        (T : RGTorusShape) (hT : T ∈ A.tori) (y : Fin 3 → ℂ),
      let Γ := rgPeriodLattice T.basis
      let value n (q : TorusFirstStepImageRow Γ n) :=
        lastMode_movingBulkRowTerm Q L M D member r sites T y n q
      ∀ n q, Summable (fun p => ‖value n q p‖) := by
  obtain ⟨L, M, b, B, rate, hb, hB, hrate, hmark⟩ :=
    lastMode_movingPlanarMarked_sizeMoment_of_smallScale_and_externalInputs A hexistence hparity D r hr hsmall
  filter_upwards [hmark] with β hmark
  intro L' M' hβ ξ hξ Q member sites T hT y Γ value
  let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
  have hvalueEq (n : ℕ) (q : TorusFirstStepImageRow Γ n) :
      value n q = lastMode_movingBulkRowTerm Q L M D member r sites T y n q :=
    (lastMode_movingBulkRowTerm_eq_of_patchChoice Q L L' M M' D member r sites T y n q).symm
  let δ := ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5)))
  let budget (S : Finset FieldOccurrence) := ∑' i : I, ENNReal.ofReal
    (Real.exp (12 * b * firstSourceTupleSize i) *
      ‖movingFirstStepSignedGlobalCoefficient Q L M D member r sites i S‖)
  let m n q (p : (Fin (n + 1) → Γ) × I) :=
    Real.exp (12 * b * firstSourceTupleSize p.2) * ‖value n q p‖
  have hroot (α : Fin 4) : (∑' S : Finset FieldOccurrence,
      if (α, 0) ∈ S then budget S else 0) ≤ δ := by
    apply lastMode_movingSignedGlobal_rootedReserve_le_of_windows Q L M D member r sites b (12 * b) hb.le
    intro n root
    have hout : (fun j => ((firstTreeWindowOutput sites n j).1,
        firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) = firstTreeWindowOutput sites n :=
      funext fun j => Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
    simpa only [hout, δ] using hmark hβ ξ hξ Q member n (firstTreeWindowSite sites n)
      (sites.injective.comp Fin.val_injective) (fun j => (firstTreeWindowOutput sites n j).1) root
  have hmass : (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p, ENNReal.ofReal (m n q p)) ≤
      4 * δ := by
    have h := lastMode_movingBulkRow_degreeMass_le Q L M D member r sites T y (12 * b) (fun _ => 1)
    simp only [one_mul] at h
    simp only [m, hvalueEq]
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · refine tsum_congr fun n => congrArg (((n + 2).factorial : ℝ≥0∞)⁻¹ * ·) ?_
      refine tsum_congr fun q => ?_
      exact ENNReal.tsum_prod'
    · change (∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α, 0) ∈ S then budget S else 0) ≤ 4 * δ
      rw [ENNReal.tsum_comm]
      exact (ENNReal.tsum_le_tsum hroot).trans_eq (by simp [tsum_fintype, nsmul_eq_mul])
  intro n q
  have hdegree : ((n + 2).factorial : ℝ≥0∞)⁻¹ *
      (∑' q, ∑' p, ENNReal.ofReal (m n q p)) ≤ 4 * δ := (ENNReal.le_tsum (f := fun n =>
        ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' p, ENNReal.ofReal (m n q p)) n).trans hmass
  have hinv : ((n + 2).factorial : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hrows : (∑' q, ∑' p, ENNReal.ofReal (m n q p)) ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top hinv] at hdegree
    exact (not_le_of_gt (lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))) hdegree
  have hs : Summable (m n q) := by
    have hq := ne_top_of_le_ne_top hrows (ENNReal.le_tsum (f := fun q => ∑' p, ENNReal.ofReal (m n q p)) q)
    have heq : (fun p => (ENNReal.ofReal (m n q p)).toReal) = m n q :=
      funext fun p => ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    rw [← heq]
    exact ENNReal.summable_toReal hq
  exact hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
      le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg (by positivity) (Nat.cast_nonneg _)))

end TiltedIsing.Impl.Transfer

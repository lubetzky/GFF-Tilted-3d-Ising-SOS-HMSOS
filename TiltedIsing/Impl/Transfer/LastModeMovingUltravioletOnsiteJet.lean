-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletActiveJet
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletJetWords
import TiltedIsing.Impl.RG.JetKernelSymbol
import Mathlib.Tactic

/-! # Onsite Fourier realization of the moving compensating jet -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The onsite product with derivatives on the white field is exactly
a diagonal Fourier term. Its normalization is the inverse volume in
the black field, canceled by the sum over sites. -/
theorem lastMode_onsiteJetPair_eq_gridDiagonal
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (w : Fin 2) (m : JetMultiIndex) :
    (∑ x : Q[Γ], ExteriorAlgebra.ι ℂ
        (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
          (jetBlackLabel w) JetMultiIndex.zero x) *
      ExteriorAlgebra.ι ℂ
        (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
          (jetWhiteLabel w) m x)) =
    ∑ χ : AddChar Q[Γ] ℂ, jetLegMultiplier (jetWhiteLabel w) m
      (finiteVolumeBBFGridMomentum Γ τ (w, χ)) •
      pair (grid.symm (w, χ)) (grid.symm (w, χ)) := by
  let Q := Q[Γ]
  let A := AddChar Q ℂ
  let V : ℂ := Fintype.card Q
  let B (χ : A) := psiB (grid.symm (w, χ))
  let W (χ : A) := psiW (grid.symm (w, χ))
  let J (χ : A) := jetLegMultiplier (jetWhiteLabel w) m
    (finiteVolumeBBFGridMomentum Γ τ (w, χ))
  have hV : V ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb : (jetBlackLabel w).val % 2 = 0 := by simp [jetBlackLabel]
  have hw : (jetWhiteLabel w).val % 2 ≠ 0 := by simp [jetWhiteLabel]
  have hfb : infraredLabelFlavor (jetBlackLabel w) = w := by fin_cases w <;> decide
  have hfw : infraredLabelFlavor (jetWhiteLabel w) = w := by fin_cases w <;> decide
  have hreadB (x : Q) : ExteriorAlgebra.ι ℂ
      (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
        (jetBlackLabel w) JetMultiIndex.zero x) = ∑ χ : A, (χ x * V⁻¹) • B χ := by
    simp only [finiteVolumeBBFSiteField, finiteVolumeBBFGridField, jetLegMultiplier_zero,
      finiteVolumeBBFCharge, hb, hfb, ite_true, one_mul, map_sum, map_smul, smul_smul]
    rfl
  have hreadW (x : Q) : ExteriorAlgebra.ι ℂ
      (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
        (jetWhiteLabel w) m x) = ∑ χ : A, (J χ * (χ x)⁻¹) • W χ := by
    simp only [finiteVolumeBBFSiteField, finiteVolumeBBFGridField,
      finiteVolumeBBFCharge, hw, hfw, ite_false, AddChar.inv_apply', map_sum, map_smul]
    rfl
  calc
    _ = ∑ x : Q, ∑ χ : A, ∑ ψ : A,
        (χ x * (ψ x)⁻¹) • ((V⁻¹ * J ψ) • (B χ * W ψ)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hreadB, hreadW, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ψ _
      rw [smul_mul_smul, smul_smul]
      congr 1
      ring
    _ = ∑ χ : A, ∑ ψ : A, (∑ x : Q, χ x * (ψ x)⁻¹) •
        ((V⁻¹ * J ψ) • (B χ * W ψ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.sum_eq_single χ]
      · rw [lastMode_charPair_sum, ite_eq_left rfl]
        change V • ((V⁻¹ * J χ) • _) = J χ • _
        rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hV, one_mul]
        rfl
      · intro ψ _ hn
        rw [lastMode_charPair_sum, ite_eq_right (Ne.symm hn), zero_smul]
      · simp

/-- Coefficients of the actual physical compensating jet in the
onsite basis with derivatives on the white field. -/
@[expose] def lastMode_compensatingJetCoefficient (P : PhysicalDispersionSetup)
    (w : Fin 2) : Option (Fin 2) → ℂ
  | none => if w = 0 then (P.s0.1 : ℂ) * P.y.1 else star ((P.s0.1 : ℂ) * P.y.1)
  | some a =>
      let v := if a = 0 then P.y.2.1 else P.y.2.2
      Complex.I * (if w = 0 then v else -star v)

/-- The affine jet in the moving chart is the constant onsite word
plus its two first-derivative words. -/
theorem lastMode_compensatingJet_eq_onsiteSymbol (P : PhysicalDispersionSetup)
    (w : Fin 2) (q : ℝ × ℝ) :
    (if w = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q) =
      ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P w a *
        jetLegMultiplier (jetWhiteLabel w) (a.elim JetMultiIndex.zero JetMultiIndex.unit) q := by
  rw [Fintype.sum_option, Fin.sum_univ_two]
  simp only [Option.elim_none, Option.elim_some, jetLegMultiplier_zero, mul_one,
    jetLegMultiplier_white_unit, lastMode_compensatingJetCoefficient]
  fin_cases w <;>
    simp [physicalDispersionJetPlus, physicalDispersionJetMinus, jetMomentumCoordinate,
      mul_assoc] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- The actual ultraviolet compensation restricted to the active grid
is a sum of onsite constant and first-derivative words. The restriction
can retain the integrated and selected modes together
(eq. (5.21) [`eq:physical-dispersion`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.compensatingForm_eq_activeOnsiteJets_of_chart
    (D : AdaptedInfraredCutoffData) {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (hcenter : ∀ ν, D.shell.p ν = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν)
    (hcutoff : ∀ q, adaptedInfraredCutoff D 0 q =
      physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member) q) {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (e : Fin m ↪ Fin d) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p
      (torusFirstStepOrientationCharacter y)⁻¹
    let q j := finiteVolumeBBFGridMomentum Γ τ (grid j)
    let A j := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid j).2⁻¹)
    (∀ i, 0 < adaptedInfraredCutoff D 0 (q (e i))) →
    ExteriorAlgebra.map (lastModeGridRestriction e) (bilinearForm d (Matrix.diagonal A)) =
      ExteriorAlgebra.map (lastModeGridRestriction e)
        (∑ v : Fin 2, ∑ a : Option (Fin 2),
          lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) v a •
            ∑ x : Q[Γ], ExteriorAlgebra.ι ℂ
                (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
                  (jetBlackLabel v) JetMultiIndex.zero x) *
              ExteriorAlgebra.ι ℂ
                (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
                  (jetWhiteLabel v) (a.elim JetMultiIndex.zero JetMultiIndex.unit) x)) := by
  intro Γ τ q A hae
  rw [S.compensatingForm_eq_activeFlavourForm_of_chart D hcenter hcutoff grid e hae]
  congr 1
  rw [show ∀ (b : Fin d → ℂ), bilinearForm d (Matrix.diagonal b) =
      ∑ i : Fin d, b i • pair i i by
    intro b
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]]
  rw [← grid.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  let J (χ : AddChar Q[Γ] ℂ) (a : Option (Fin 2)) :=
    jetLegMultiplier (jetWhiteLabel v) (a.elim JetMultiIndex.zero JetMultiIndex.unit)
      (finiteVolumeBBFGridMomentum Γ τ (v, χ))
  let H (χ : AddChar Q[Γ] ℂ) := pair (grid.symm (v, χ)) (grid.symm (v, χ))
  let c := lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) v
  calc
    _ = ∑ χ, ∑ a, (c a * J χ a) • H χ := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [Equiv.apply_symm_apply, lastMode_compensatingJet_eq_onsiteSymbol, Finset.sum_smul]
      simp only [J, H, c, Γ, τ, Equiv.apply_symm_apply]
    _ = ∑ a, c a • ∑ χ, J χ a • H χ := by
      rw [Finset.sum_comm]
      simp only [Finset.smul_sum, smul_smul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [lastMode_onsiteJetPair_eq_gridDiagonal Γ τ grid v
        (a.elim JetMultiIndex.zero JetMultiIndex.unit)]

set_option backward.isDefEq.respectTransparency false in
/-- The actual ultraviolet compensation restricted to the active grid
is a sum of onsite constant and first-derivative words. The restriction
can retain the integrated and selected modes together
(eq. (5.21) [`eq:physical-dispersion`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.compensatingForm_eq_activeOnsiteJets
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi) {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (e : Fin m ↪ Fin d) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p
      (torusFirstStepOrientationCharacter y)⁻¹
    let q j := finiteVolumeBBFGridMomentum Γ τ (grid j)
    let A j := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid j).2⁻¹)
    (∀ i, 0 < adaptedInfraredCutoff M.infrared 0 (q (e i))) →
    ExteriorAlgebra.map (lastModeGridRestriction e) (bilinearForm d (Matrix.diagonal A)) =
      ExteriorAlgebra.map (lastModeGridRestriction e)
        (∑ v : Fin 2, ∑ a : Option (Fin 2),
          lastMode_compensatingJetCoefficient M.physical v a •
            ∑ x : Q[Γ], ExteriorAlgebra.ι ℂ
                (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
                  (jetBlackLabel v) JetMultiIndex.zero x) *
              ExteriorAlgebra.ι ℂ
                (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
                  (jetWhiteLabel v) (a.elim JetMultiIndex.zero JetMultiIndex.unit) x)) := by
  obtain ⟨hcenter, hcutoff⟩ := M.physicalOuterChart_eq (sourceFastSetup S.family S.member) hP hχ
  simpa only [hP] using S.compensatingForm_eq_activeOnsiteJets_of_chart M.infrared hcenter hcutoff grid e

end TiltedIsing.Impl.Transfer

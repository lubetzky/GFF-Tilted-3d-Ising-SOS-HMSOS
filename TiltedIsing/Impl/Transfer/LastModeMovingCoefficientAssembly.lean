-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalCoefficients
import all TiltedIsing.Impl.Transfer.LastModeMovingTerminalCoefficients
import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.Transfer.LastModeMovingTerminalCanonicalAction
import TiltedIsing.Impl.RG.BulkFirstStepMatchingExponential
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.Tactic

/-! # Coefficient bounds after restoring the selected kinetic exponential -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Lozenge Dimers
open scoped FirstSourceGaussianBanach

private theorem lastMode_pairs_scalar
    (x y z : ℂ) :
    grassmannScalarPart 2
      (x • pair 0 0 + y • pair 1 1 + z • (pair 0 0 * pair 1 1)) = 0 := by
  rw [lastMode_pair_product_monomial, lastMode_pair₀_monomial, lastMode_pair₁_monomial]
  simp (disch := decide) [grassmannScalarPart, Module.Basis.coord_apply, Module.Basis.repr_self]

private theorem lastMode_pairs_even (x y z : ℂ) :
    GrassmannEven (x • pair (n := 2) 0 0 + y • pair 1 1 + z • (pair 0 0 * pair 1 1)) := by
  have h₀ : GrassmannEven (pair (n := 2) 0 0) := by
    rw [lastMode_pair₀_monomial]
    have hcard : Even ({0, 2} : Finset (Fin 4)).card := by
      rw [Finset.card_pair (by decide : (0 : Fin 4) ≠ 2)]
      exact ⟨1, rfl⟩
    exact grassmannEven_of_mem_exteriorPower hcard (monomialBasis_mem_exteriorPower _)
  have h₁ : GrassmannEven (pair (n := 2) 1 1) := by
    rw [lastMode_pair₁_monomial]
    have hcard : Even ({1, 3} : Finset (Fin 4)).card := by
      rw [Finset.card_pair (by decide : (1 : Fin 4) ≠ 3)]
      exact ⟨1, rfl⟩
    exact grassmannEven_of_mem_exteriorPower hcard (monomialBasis_mem_exteriorPower _)
  exact ((h₀.smul x).add (h₁.smul y)).add ((h₀.mul h₁).smul z)

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_norm_connectedCoefficients (x y z : ℂ) :
    let H := x • pair (n := 2) 0 0 + y • pair 1 1 + z • (pair 0 0 * pair 1 1)
    let C := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
    ‖x‖ + ‖y‖ + ‖z‖ ≤ C * ‖H‖ := by
  intro H C
  let L₀ := ((monomialBasis 2).coord {0, 2}).toContinuousLinearMap
  let L₁ := ((monomialBasis 2).coord {1, 3}).toContinuousLinearMap
  let L₄ := ((monomialBasis 2).coord Finset.univ).toContinuousLinearMap
  have hrepr : H = x • monomialBasis 2 ({0, 2} : Finset (Fin 4)) +
      y • monomialBasis 2 ({1, 3} : Finset (Fin 4)) + (-z) • monomialBasis 2 Finset.univ := by
    dsimp only [H]
    rw [lastMode_pair_product_monomial, lastMode_pair₀_monomial, lastMode_pair₁_monomial,
      smul_neg, neg_smul]
  have h₀ : L₀ H = x := by
    change (monomialBasis 2).coord {0, 2} H = _
    rw [hrepr]
    simp (disch := decide) [Module.Basis.coord_apply, Module.Basis.repr_self]
  have h₁ : L₁ H = y := by
    change (monomialBasis 2).coord {1, 3} H = _
    rw [hrepr]
    simp (disch := decide) [Module.Basis.coord_apply, Module.Basis.repr_self]
  have h₄ : L₄ H = -z := by
    change (monomialBasis 2).coord Finset.univ H = _
    rw [hrepr]
    simp (disch := decide) [Module.Basis.coord_apply, Module.Basis.repr_self]
  have e₀ := L₀.le_opNorm H
  have e₁ := L₁.le_opNorm H
  have e₄ := L₄.le_opNorm H
  rw [h₀] at e₀
  rw [h₁] at e₁
  rw [h₄, norm_neg] at e₄
  simpa only [C, add_mul] using add_le_add (add_le_add e₀ e₁) e₄

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_add_kinetic_of_terminal_shape (Q : Algebra 2)
    (hshape : Q = grassmannScalarPart 2 Q • 1 + (monomialBasis 2).coord {0, 2} Q • pair 0 0 +
      (monomialBasis 2).coord {1, 3} Q • pair 1 1 -
      (monomialBasis 2).coord Finset.univ Q • (pair 0 0 * pair 1 1))
    (hC : grassmannScalarPart 2 Q ≠ 0) (a : Fin 2 → ℂ) (α : ℂ) :
    let X := α • (Q * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal a)))
    let C := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
    ∃ bp bm bpm : ℂ,
      X = grassmannScalarPart 2 X • (1 + bp • pair 0 0 + bm • pair 1 1 +
        bpm • (pair 0 0 * pair 1 1)) ∧
      ‖bp - a 0‖ + ‖bm - a 1‖ + ‖bpm - bp * bm‖ ≤
        C * ‖finiteVolumeConnectedInteraction ((grassmannScalarPart 2 Q)⁻¹ • Q)‖ := by
  classical
  intro X C
  let Bp : Algebra 2 := pair 0 0
  let Bm : Algebra 2 := pair 1 1
  let B := Bp * Bm
  let c := grassmannScalarPart 2 Q
  let up := c⁻¹ * (monomialBasis 2).coord {0, 2} Q
  let um := c⁻¹ * (monomialBasis 2).coord {1, 3} Q
  let w := -(c⁻¹ * (monomialBasis 2).coord Finset.univ Q)
  let v := w - up * um
  let U := up • Bp + um • Bm + v • B
  let K := bilinearForm 2 (Matrix.diagonal a)
  let bp := a 0 + up
  let bm := a 1 + um
  let bpm := bp * bm + v
  have hc : c ≠ 0 := hC
  have hn : IsNilpotent U := grassmannEven_zeroScalar_isNilpotent _
    (lastMode_pairs_even up um v) (lastMode_pairs_scalar up um v)
  have hpart : c⁻¹ • Q = NormedSpace.exp U := by
    rw [show NormedSpace.exp U = 1 + up • Bp + um • Bm + w • B from
      lastMode_exp_eq_of_coefficients up um w]
    conv_lhs => rw [hshape]
    simp only [c, smul_add, smul_smul, inv_mul_cancel₀ hC, one_smul, up, um, w, neg_smul, smul_neg,
      sub_eq_add_neg, Bp, Bm, B]
  have hlog : finiteVolumeConnectedInteraction (c⁻¹ • Q) = U := by
    rw [hpart, firstBulkNormedExp_eq_nilpotentExp _ hn, finiteVolumeConnectedInteraction_nilpotentExp _ hn]
  have hQ : Q = c • NormedSpace.exp U := by rw [← hpart, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hK : K = a 0 • Bp + a 1 • Bm := by
    have hdiag : K = ∑ i : Fin 2, a i • pair i i := by
      simp [K, bilinearForm, Matrix.diagonal_apply, ite_smul]
    rw [hdiag, Fin.sum_univ_two]
  have hcoeff : U + K = bp • Bp + bm • Bm + (bpm - bp * bm) • B := by
    rw [hK, show bpm - bp * bm = v by dsimp only [bpm]; ring]
    simp only [U, bp, bm, add_smul]
    abel
  let +nondep : NormedAlgebra ℚ (Algebra 2) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hX : X = (α * c) • (1 + bp • Bp + bm • Bm + bpm • B) := by
    change α • (Q * IsNilpotent.exp K) = _
    rw [hQ, ← firstBulkNormedExp_eq_nilpotentExp K ⟨_, bilinearForm_pow_eq_zero _⟩,
      smul_mul_assoc, smul_smul, ← NormedSpace.exp_add_of_commute (bilinearForm_commute _ U).symm,
      hcoeff, lastMode_exp_eq_of_coefficients]
  have hscalar : grassmannScalarPart 2 X = α * c := by
    rw [hX, map_smul]
    have h := lastMode_pairs_scalar bp bm bpm
    change grassmannScalarPart 2 (bp • Bp + bm • Bm + bpm • B) = 0 at h
    rw [show (1 + bp • Bp + bm • Bm + bpm • B) = 1 + (bp • Bp + bm • Bm + bpm • B) by abel,
      map_add, h, add_zero]
    simp [grassmannScalarPart, ← monomialBasis_empty]
  refine ⟨bp, bm, bpm, hscalar.symm ▸ hX, ?_⟩
  rw [show bp - a 0 = up by dsimp only [bp]; ring,
    show bm - a 1 = um by dsimp only [bm]; ring,
    show bpm - bp * bm = v by dsimp only [bpm]; ring, hlog]
  exact lastMode_norm_connectedCoefficients up um v

set_option backward.isDefEq.respectTransparency false in
/-- Restore the bare kinetic coefficients on the actual terminal chart.
The changes in the diagonal quadratic terms and the connected quartic
are bounded by one fixed four-field norm constant times the terminal
connected norm (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.terminalChart_coefficients_of_nonzeroScalar
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (ω : Fin S.discarded → Fin 2) (p : Fin 2 → ℝ × ℝ)
    (hθ : ∀ x, ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) (hU : WitnessGridChartBalanced U)
    (g : Fin d → ℂ) (c : ℂ) (a : Fin 2 → ℂ) (α : ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let X := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    let sel := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
      Fin.natAdd S.discarded
    let Q := finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id
      (c • lastModeGridRestriction sel) (IsNilpotent.exp X)
    grassmannScalarPart 2 Q ≠ 0 →
    let Y := α • (Q * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal a)))
    let C := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
    ∃ bp bm bpm : ℂ,
      Y = grassmannScalarPart 2 Y • (1 + bp • pair 0 0 + bm • pair 1 1 +
        bpm • (pair 0 0 * pair 1 1)) ∧
      ‖bp - a 0‖ + ‖bm - a 1‖ + ‖bpm - bp * bm‖ ≤
        C * ‖finiteVolumeConnectedInteraction ((grassmannScalarPart 2 Q)⁻¹ • Q)‖ := by
  intro Γ τ X sel Q hQ
  exact lastMode_add_kinetic_of_terminal_shape Q
    (S.terminalChart_polynomial_eq_scalar_add_pairs ω p hθ grid κ ρ s hρ hs U hU g c) hQ a α

set_option backward.isDefEq.respectTransparency false in
/-- Uniformly over the matched family and allowed shapes, a small terminal
chart gives the coefficient readout in the exact stopped field units.
Restoring the bare kinetic exponential adds its diagonal coefficients
and preserves the connected quartic (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_causalTerminalCoefficients_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily)
    (H lo hi ρ : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hρ : 0 < ρ) :
    ∃ ε η C : ℝ, 0 < ε ∧ 0 < η ∧ 0 < C ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H →
      let s := infraredScale M.infrared.shell (S.J + 1)
      lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
      (∀ ν, adaptedInfraredCutoff M.infrared (S.J + 1)
        (physicalTorusChartDifference (S.momentum
          (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν))))
          (M.infrared.shell.p ν)) = 1) →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
      (∀ j ≤ S.J, |M.bulk.referenceNormalization (j + 1) /
        M.bulk.referenceNormalization j - 1| ≤ ε) →
      ∀ (ω : Fin S.discarded → Fin 2) {d : ℕ}
        (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
        (κ : ℝ), 0 ≤ κ →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      (∀ x, ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1) →
      ∀ (U : FiniteVolumeJetChart Γ), WitnessGridChartBalanced U →
      let Z := M.bulk.referenceNormalization S.J
      let selected := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
        Fin.natAdd S.discarded
      let e₀ := (S.discardedGridEmbedding ω).trans grid.symm.toEmbedding
      let G (i : Fin d) := if i ∈ Finset.univ.image e₀ then
        let x := finiteVolumeBBFGridMomentum Γ τ (grid i)
        let l := linearDispersion M.infrared.shell (grid i).1 x
        let r := localDispersion M.infrared.shell (grid i).1 x - l
        (Z : ℂ) * ((adaptedInfraredCutoff M.infrared (S.J + 1) x : ℂ) / ((Z : ℂ) * l + r))
        else 0
      ‖U‖ < η →
      let X := finiteVolumeBBFGridChartPolynomial Γ M.infrared.shell.p τ grid κ ρ s U
      let Q := finiteVolumeShellMoment (Matrix.diagonal G) LinearMap.id
        ((Real.sqrt (T.scale : ℝ) : ℂ) • lastModeGridRestriction selected)
        (IsNilpotent.exp X)
      ∀ (bare : Fin 2 → ℂ) (α : ℂ),
      let Y := α • (Q * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)))
      ∃ bp bm bpm : ℂ,
        Y = grassmannScalarPart 2 Y • (1 + bp • pair 0 0 + bm • pair 1 1 +
          bpm • (pair 0 0 * pair 1 1)) ∧
        ‖bp - bare 0‖ + ‖bm - bare 1‖ + ‖bpm - bp * bm‖ ≤ C * ‖U‖ := by
  obtain ⟨ε, η, B, hε, hη, hB, hbound⟩ :=
    lastMode_causalTerminalCanonicalAction_le_of_matchedFamily F H lo hi ρ hH hlo hhi hρ
  let C := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
    ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
    ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
  refine ⟨ε, η, max 1 C * B, hε, hη, mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hB, ?_⟩
  intro a β δ w Dk M hM T y S hshape s hs₁ hs₂ hplateau hnear hratio ω d grid κ hκ Γ τ hθ U hU
    Z selected e₀ G hsmall X Q bare α Y
  have hnorm := hbound a M hM S hshape hs₁ hs₂ hplateau hnear hratio ω grid κ hκ U hU hsmall
  have hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
  have hnil : IsNilpotent X :=
    (witnessGridChartPolynomial_even_nilpotent Γ M.infrared.shell.p τ grid κ ρ s hρ hs U hU).2
  dsimp only at hnorm
  rw [firstBulkNormedExp_eq_nilpotentExp _ hnil] at hnorm
  change grassmannScalarPart 2 Q ≠ 0 ∧
    ‖finiteVolumeConnectedInteraction ((grassmannScalarPart 2 Q)⁻¹ • Q)‖ ≤ B * ‖U‖ at hnorm
  obtain ⟨bp, bm, bpm, hcoeff, hsmallCoeff⟩ :=
    S.terminalChart_coefficients_of_nonzeroScalar ω M.infrared.shell.p hθ grid κ ρ s hρ hs U hU G
      (Real.sqrt (T.scale : ℝ) : ℂ) bare α hnorm.1
  refine ⟨bp, bm, bpm, hcoeff, ?_⟩
  change _ ≤ C * ‖finiteVolumeConnectedInteraction ((grassmannScalarPart 2 Q)⁻¹ • Q)‖ at hsmallCoeff
  exact hsmallCoeff.trans ((mul_le_mul (le_max_right 1 C) hnorm.2 (norm_nonneg _) (by positivity)).trans_eq
    (mul_assoc _ _ _).symm)

end TiltedIsing.Impl.Transfer

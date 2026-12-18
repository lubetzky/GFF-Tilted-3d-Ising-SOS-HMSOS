-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOnsiteJet

/-! # The compensating jet on the complete native quotient section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer
open scoped Classical Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The onsite compensator keeps the constant black slot and the original
white derivative slot at every quotient site. -/
@[expose] noncomputable def uvFieldNativeSectionCompensator
    {T : RGTorusShape} {m : ℕ} (P : PhysicalDispersionSetup)
    (ix : Fin m ≃ JetLeg × Q[T]) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ w : Fin 2, ∑ a : Option (Fin 2), ∑ x : Q[T],
    Matrix.single (ix.symm ((jetBlackLabel w, JetMultiIndex.zero), x))
      (ix.symm ((jetWhiteLabel w, a.elim JetMultiIndex.zero JetMultiIndex.unit), x))
      (lastMode_compensatingJetCoefficient P w a)

private theorem uvField_quotientCharacter_sum {T : RGTorusShape}
    (χ ψ : AddChar Q[T] ℂ) :
    (∑ x : Q[T], χ x * (ψ x)⁻¹) =
      if χ = ψ then (Fintype.card Q[T] : ℂ) else 0 := by
  have hs : (∑ x : Q[T], χ x * (ψ x)⁻¹) = ∑ x : Q[T], (χ / ψ) x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [AddChar.div_apply, AddChar.map_neg_eq_inv]
  rw [hs, AddChar.sum_eq_ite]
  have he : χ / ψ = 0 ↔ χ = ψ := by
    change χ / ψ = 1 ↔ χ = ψ
    rw [div_eq_one]
  simp only [he]

/-- On the complete quotient the onsite compensator reads exactly as the
sampled affine jet. The actual black and white waves carry the shifted
momenta in their jet factors and opposite quotient characters. -/
theorem uvFieldNativeSection_compensator_gridDiagonal
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Q[T]) (P : PhysicalDispersionSetup) :
    let τ := G.flavorTwist O
    let B : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
      finiteVolumeBBFGridBlack Γ[T] τ (infraredLabelFlavor (ix l).1.1, (ix l).1.2, (ix l).2)
        (G.grid i)
    let W : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
      finiteVolumeBBFGridWhite Γ[T] τ (infraredLabelFlavor (ix l).1.1, (ix l).1.2, (ix l).2)
        (G.grid i)
    B.transpose * uvFieldNativeSectionCompensator P ix * W =
      Matrix.diagonal fun i =>
        let q := finiteVolumeBBFGridMomentum Γ[T] τ (G.grid i)
        if (G.grid i).1 = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q := by
  intro τ B W
  have hBlack (w : Fin 2) : infraredLabelFlavor (jetBlackLabel w) = w := by fin_cases w <;> decide
  have hWhite (w : Fin 2) : infraredLabelFlavor (jetWhiteLabel w) = w := by fin_cases w <;> decide
  have hEntry (i j : Fin G.modes) (w : Fin 2) (a : Option (Fin 2)) (x : Q[T]) :
      (B.transpose *
        Matrix.single (ix.symm ((jetBlackLabel w, JetMultiIndex.zero), x))
          (ix.symm ((jetWhiteLabel w, a.elim JetMultiIndex.zero JetMultiIndex.unit), x))
          (lastMode_compensatingJetCoefficient P w a) * W) i j =
      (if w = (G.grid i).1 then (Fintype.card Q[T] : ℂ)⁻¹ * (G.grid i).2 x else 0) *
        lastMode_compensatingJetCoefficient P w a *
      (if w = (G.grid j).1 then
        jetLegMultiplier (jetWhiteLabel w) (a.elim JetMultiIndex.zero JetMultiIndex.unit)
          (finiteVolumeBBFGridMomentum Γ[T] τ (G.grid j)) * ((G.grid j).2 x)⁻¹ else 0) := by
    let b := ix.symm ((jetBlackLabel w, JetMultiIndex.zero), x)
    let v := ix.symm ((jetWhiteLabel w, a.elim JetMultiIndex.zero JetMultiIndex.unit), x)
    change (B.transpose * Matrix.single b v (lastMode_compensatingJetCoefficient P w a) * W) i j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single v]
    · rw [Matrix.mul_single_apply_same]
      change B b i * lastMode_compensatingJetCoefficient P w a * W v j = _
      simp [B, W, b, v, finiteVolumeBBFGridBlack, finiteVolumeBBFGridWhite, hBlack, hWhite,
        jetLegMultiplier_zero]
    · intro k _ hk
      have hz : (B.transpose * Matrix.single b v (lastMode_compensatingJetCoefficient P w a)) i k = 0 := by
        simp [Matrix.mul_apply, Ne.symm hk]
      rw [hz, zero_mul]
    · simp
  ext i j
  simp only [uvFieldNativeSectionCompensator, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, hEntry]
  rw [Finset.sum_eq_single (G.grid i).1]
  · by_cases hf : (G.grid i).1 = (G.grid j).1
    · simp only [hf, ite_true]
      have hSum (a : Option (Fin 2)) :
          (∑ x : Q[T], ((Fintype.card Q[T] : ℂ)⁻¹ * (G.grid i).2 x) *
            lastMode_compensatingJetCoefficient P (G.grid i).1 a *
            (jetLegMultiplier (jetWhiteLabel (G.grid i).1)
              (a.elim JetMultiIndex.zero JetMultiIndex.unit)
              (finiteVolumeBBFGridMomentum Γ[T] τ (G.grid j)) * ((G.grid j).2 x)⁻¹)) =
          if i = j then lastMode_compensatingJetCoefficient P (G.grid i).1 a *
            jetLegMultiplier (jetWhiteLabel (G.grid i).1)
              (a.elim JetMultiIndex.zero JetMultiIndex.unit)
              (finiteVolumeBBFGridMomentum Γ[T] τ (G.grid j)) else 0 := by
        let N : ℂ := Fintype.card Q[T]
        let c := lastMode_compensatingJetCoefficient P (G.grid i).1 a
        let d := jetLegMultiplier (jetWhiteLabel (G.grid i).1)
          (a.elim JetMultiIndex.zero JetMultiIndex.unit)
          (finiteVolumeBBFGridMomentum Γ[T] τ (G.grid j))
        calc
          _ = c * d * (N⁻¹ * ∑ x : Q[T], (G.grid i).2 x * ((G.grid j).2 x)⁻¹) := by
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            dsimp only [c, d, N]
            ring
          _ = _ := by
            rw [uvField_quotientCharacter_sum (T := T)]
            have he : (G.grid i).2 = (G.grid j).2 ↔ i = j :=
              ⟨fun h => G.grid.injective (Prod.ext hf h), fun h => congrArg (fun k => (G.grid k).2) h⟩
            rw [if_congr he rfl rfl]
            have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            change c * d * (N⁻¹ * (if i = j then N else 0)) = if i = j then c * d else 0
            by_cases hij : i = j <;> simp only [hij, ite_true, ite_false, inv_mul_cancel₀ hN,
              mul_one, mul_zero]
      simp_rw [← hf, hSum]
      by_cases hij : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq, lastMode_compensatingJet_eq_onsiteSymbol]
        simp only [ite_true]
      · simp [hij, Matrix.diagonal_apply_ne]
    · have hij : i ≠ j := fun h => hf (congrArg (fun k => (G.grid k).1) h)
      simp [hf, hij, Matrix.diagonal_apply_ne]
  · intro w _ hw
    simp [hw]
  · simp

end TiltedIsing.Impl.RG.Packet3

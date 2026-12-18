-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSameGrid
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPeriodTransport
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
import Mathlib.Tactic

/-! # The representative phase and the signed output gauge of the same ordered row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

private theorem ultraviolet_sameGridOutputGauge
    (y : Fin 3 → ℂ) (p : Fin 2 → ℝ × ℝ) (w : Fin 2) (b : Bool) (z : HexCoord) :
    let t := torusFirstStepModeCoordinates z
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let χ := if b then (τ w)⁻¹ else τ w
    let φ := finiteVolumeJetChargeCharacter
      (if b then jetBlackLabel w else jetWhiteLabel w) (p w)
    χ t * φ t * torusFirstStepImageVertexPhase y (z, !b) =
      if b then 1 else -torusFirstStepModeGauge y := by
  intro t τ χ φ
  let η := torusFirstStepOrientationCharacter y
  let f := finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w)
  have hτ : τ w t = f t * (η t)⁻¹ := by
    change f t * η⁻¹ t = _
    rw [AddChar.inv_apply']
  have hw : finiteVolumeJetChargeCharacter (jetWhiteLabel w) (p w) t = (f t)⁻¹ := by
    change Complex.exp (Complex.I * ((jetLabelSign (jetWhiteLabel w) *
      momentumPairing (p w) (rgIntegerDisplacement t) : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * ((jetLabelSign (jetBlackLabel w) *
        momentumPairing (p w) (rgIntegerDisplacement t) : ℝ) : ℂ)))⁻¹
    rw [← Complex.exp_neg]
    congr 1
    simp [jetLabelSign, jetBlackLabel, jetWhiteLabel]
  have hf := (f.val_isUnit t).ne_zero
  have hη := (η.val_isUnit t).ne_zero
  cases b
  · change τ w t * finiteVolumeJetChargeCharacter (jetWhiteLabel w) (p w) t *
      ((-1) * (torusFirstStepModeGauge y * η t)) =
      -torusFirstStepModeGauge y
    rw [hτ, hw]
    field_simp <;> ring
  · change ((τ w)⁻¹) t * f t * (1 * (η t)⁻¹) = 1
    rw [AddChar.inv_apply', hτ, mul_inv, inv_inv]
    field_simp

set_option backward.isDefEq.respectTransparency false in
/-- Converting the lifted planar comparison to the shell row cancels
each relative lift phase against the physical vertex gauge at the same twist.
The remaining factor is the product of the white-leg sign and its
coordinate gauge, with no permutation of the ordered slots
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletSameGridRow_gaugeCancellation
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (p : Fin 2 → ℝ × ℝ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) (w : Fin (n + 2) → Fin 2) :
    let Γ := rgPeriodLattice T.basis
    let Λ := torusFirstStepModePeriodLattice T
    let b := q.1
    let α j := (ultravioletWordLabels id b w j).1
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let χ j := if b j then (τ (w j))⁻¹ else τ (w j)
    let x j := torusFirstStepModeQuotientEquiv T (q.2 j)
    let z := torusFirstStepImageLift Γ n q
    let u j := torusFirstStepModeCoordinates (z j)
    let v j := infraredTorusImageEquiv Λ (x j, 0)
    let G := ∏ j, finiteVolumeBBFLegGauge Λ τ (α j.succ) (x j)
    let phase := (∏ j, χ j.succ (u j.succ - v j)) *
      infraredFermiPhase p α u
    G * phase * (∏ j, torusFirstStepImageVertexPhase y (z j, !b j)) =
      ∏ j, if b j then 1 else -torusFirstStepModeGauge y := by
  classical
  intro Γ Λ b α τ χ x z u v G phase
  let φ j := finiteVolumeJetChargeCharacter
    (if b j then jetBlackLabel (w j) else jetWhiteLabel (w j)) (p (w j))
  have hG : G = ∏ j, χ j.succ (v j) := by
    apply Finset.prod_congr rfl
    intro j _
    have hw₀ (k : Fin 2) : infraredLabelFlavor (jetBlackLabel k) = k := by fin_cases k <;> rfl
    have hw₁ (k : Fin 2) : infraredLabelFlavor (jetWhiteLabel k) = k := by fin_cases k <;> rfl
    have hb (k : Fin 2) : (jetBlackLabel k).val % 2 = 0 := by simp [jetBlackLabel]
    have hw (k : Fin 2) : (jetWhiteLabel k).val % 2 ≠ 0 := by simp [jetWhiteLabel]
    cases h : b j.succ <;>
      simp only [α, ultravioletWordLabels, id_eq, χ, v, finiteVolumeBBFLegGauge, h,
        Bool.false_eq_true, ite_false, ite_true, hw₀, hw₁, hb, hw, AddChar.inv_apply']
  have hu : u 0 = 0 := by simp [u, z, torusFirstStepImageLift]
  have hχ : (∏ j, χ j.succ (v j)) * (∏ j, χ j.succ (u j.succ - v j)) =
      ∏ j, χ j (u j) := by
    conv => rhs; rw [Fin.prod_univ_succ, hu, AddChar.map_zero_eq_one, one_mul]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [← AddChar.map_add_eq_mul, add_sub_cancel]
  rw [show phase = (∏ j, χ j.succ (u j.succ - v j)) * (∏ j, φ j (u j)) by
    unfold phase
    rw [ultravioletFermiPhase_eq_prod], ← mul_assoc, hG, hχ,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ =>
    ultraviolet_sameGridOutputGauge y p (w j) (b j) (z j)

end TiltedIsing.Impl.Transfer

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickExteriorContraction

import Mathlib.Tactic

/-! # Joined mass of directly retained exterior coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

private theorem wickJoined_average_le {n : ℕ}
    (G F : (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ t u : ℝ)
    (hG : ∀ a x, ‖G a x‖ₑ ≤ ((n + 1).factorial : ENNReal)⁻¹ *
      ∑ π : Equiv.Perm (Fin (n + 1)), ‖F (a ∘ π) (jetRelativePermute π x)‖ₑ) :
    (∑' a, ∑' x, ‖G a x‖ₑ * ENNReal.ofReal
      (u ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites t x.val)))) ≤
    ∑' a, ∑' x, ‖F a x‖ₑ * ENNReal.ofReal
      (u ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites t x.val))) := by
  let c : ENNReal := ((n + 1).factorial : ENNReal)⁻¹
  let w (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :=
    ENNReal.ofReal (u ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites t x.val)))
  let B (π : Equiv.Perm (Fin (n + 1))) a x := ‖F (a ∘ π) (jetRelativePermute π x)‖ₑ * w a x
  have htotal π : (∑' a, ∑' x, B π a x) = ∑' a, ∑' x, ‖F a x‖ₑ * w a x := by
    have hw (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
        w (a ∘ π) (jetRelativePermute π x) = w a x := by
      simp only [w, jetWordOrder_comp, wickSpatialLength_sites_relativePermute]
    have hx (a : Fin (n + 1) → JetLeg) :
        (∑' x, B π a x) = ∑' x, ‖F (a ∘ π) x‖ₑ * w (a ∘ π) x := by
      calc
        _ = ∑' x, ‖F (a ∘ π) (jetRelativePermute π x)‖ₑ * w (a ∘ π) (jetRelativePermute π x) :=
          tsum_congr (fun x => by rw [hw])
        _ = _ := (jetRelativePermute π).tsum_eq (fun x => ‖F (a ∘ π) x‖ₑ * w (a ∘ π) x)
    simp_rw [hx]
    exact (jetOccurrencePermute (A := JetLeg) π).tsum_eq (fun a => ∑' x, ‖F a x‖ₑ * w a x)
  calc
    _ ≤ ∑' a, ∑' x, c * ∑ π, B π a x := by
      refine ENNReal.tsum_le_tsum (fun a => ENNReal.tsum_le_tsum (fun x => ?_))
      simpa only [B, c, mul_assoc, Finset.sum_mul] using mul_le_mul_left (hG a x) (w a x)
    _ = c * ∑ π, ∑' a, ∑' x, B π a x := by
      simp_rw [ENNReal.tsum_mul_left]
      congr 1
      calc
        _ = ∑' a, ∑' π : Equiv.Perm (Fin (n + 1)), ∑' x, B π a x := by
          apply tsum_congr
          intro a
          simpa only [tsum_fintype] using (ENNReal.tsum_comm (f := fun x π => B π a x))
        _ = _ := by
          simpa only [tsum_fintype] using (ENNReal.tsum_comm (f := fun a π => ∑' x, B π a x))
    _ = _ := by
      simp only [htotal, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

private theorem wickJoined_sum_norm_le {A X I J : Type*} [Fintype I] [Fintype J]
    (D : I → J → A → X → ℂ) (w : A → X → ENNReal) (c : ℂ) :
    (∑' a, ∑' x, ‖c * ∑ i, ∑ j, D i j a x‖ₑ * w a x) ≤
      ‖c‖ₑ * ∑' a, ∑' x, (∑ i, ∑ j, ‖D i j a x‖ₑ) * w a x := by
  simp_rw [enorm_mul, mul_assoc, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun a => ENNReal.tsum_le_tsum (fun x =>
    mul_le_mul_right (mul_le_mul_left ((enorm_sum_le _ _).trans
      (Finset.sum_le_sum (fun i _ => enorm_sum_le _ _))) (w a x)) _))

/-- The exterior average costs one in the joined spatial weight. The
complete-label contractions retain their signed internal site sums,
and the datum normalization stays outside the complete-label mass.
This comparison controls the directly retained high-degree sector. -/
theorem oneStepMaskedContraction_rescaled_joinedMass_le_sineCompleteCoefficients_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    {g : JetKernelOneStepPairingData p} {κ η b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (hη : 0 ≤ η) (hb : 0 < b) (hK : ∀ i, (K i).FiniteAt η b s)
    (hdeg : ∀ i, 2 ≤ (d.words i).length) (heven : ∀ i, Even (d.words i).length)
    (hn : 2 ≤ n + 1)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (ρ t u : ℝ) :
    let G := (JetKernel.oneStepMaskedContraction g d hn heven mask K).rescaleJets s
    let w (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :=
      ENNReal.ofReal (u ^ jetWordOrder a * Real.exp (ρ * wickSpatialLength (wickSpatialSites t x.val)))
    (∑' a : Fin (n + 1) → JetLeg, ∑' x : RGAnchoredPositionTuple n, ‖G.value (n + 1) a x.val‖ₑ * w a x) ≤
      ‖jetKernelOneStepDatumNormalization d‖ₑ *
        ∑' a : Fin (n + 1) → JetLeg, ∑' x : RGAnchoredPositionTuple n,
          (∑ h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex,
            ∑ α : Fin (q + q) → JetLeg, ‖wickSineCompleteCoefficient d h g s mask K (Fin.append α a) x‖ₑ) *
              w a x := by
  intro G w
  let C (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :=
    ∑ h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex,
      ∑ α : Fin (q + q) → JetLeg, wickSineCompleteCoefficient d h g s mask K (Fin.append α a) x
  let F a x := jetKernelOneStepDatumNormalization d * C a x
  have haverage (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
      ‖G.value (n + 1) a x.val‖ₑ ≤ ((n + 1).factorial : ENNReal)⁻¹ *
        ∑ π : Equiv.Perm (Fin (n + 1)), ‖F (a ∘ π) (jetRelativePermute π x)‖ₑ := by
    have hcoef := oneStepMaskedContraction_rescaled_eq_sineCompleteCoefficients_of_finiteAt
      d S mask K hη hb hK hdeg heven hn root pivot hpin a x
    change G.value _ a x.val = _ at hcoef
    rw [hcoef, enorm_mul, enorm_mul, enorm_inv (by exact_mod_cast Nat.factorial_ne_zero (n + 1))]
    have hc : ‖((n + 1).factorial : ℂ)‖ₑ = ((n + 1).factorial : ENNReal) := by simp [enorm]
    rw [hc, mul_comm ‖jetKernelOneStepDatumNormalization d‖ₑ, mul_assoc]
    apply mul_le_mul_right
    refine (mul_le_mul_right (enorm_sum_le _ _) _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro π _
    have hs : ‖(Equiv.Perm.sign π : ℂ)‖ₑ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    have hphase : ‖renormalizedLatticeCharacter
        (jetWordMomentum p (a ∘ π)) (x.val (π 0))‖ₑ = 1 := by
      simp [enorm, renormalizedLatticeCharacter]
    change ‖jetKernelOneStepDatumNormalization d‖ₑ *
      ‖(Equiv.Perm.sign π : ℂ) *
        renormalizedLatticeCharacter (jetWordMomentum p (a ∘ π)) (x.val (π 0)) *
          C (a ∘ π) (jetRelativePermute π x)‖ₑ ≤
      ‖F (a ∘ π) (jetRelativePermute π x)‖ₑ
    simp only [enorm_mul, hs, hphase, one_mul, F, le_rfl]
  refine (wickJoined_average_le (fun a x => G.value (n + 1) a x.val) F ρ t u haverage).trans ?_
  exact wickJoined_sum_norm_le (fun h α a x => wickSineCompleteCoefficient d h g s mask K
    (Fin.append α a) x) w (jetKernelOneStepDatumNormalization d)

end TiltedIsing.Impl.RG.Packet3

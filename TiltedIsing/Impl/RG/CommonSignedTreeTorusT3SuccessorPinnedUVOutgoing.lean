-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSignedEmission
public import TiltedIsing.Impl.RG.JetKernelNorm
public import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct
import Mathlib.Tactic

/-! # Pinning the outgoing sites of a lifted UV quartic -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical

local notation "Pt" => ℤ × ℤ

/-- For the colours black, white, black, white, change from the
primitive translation, relative outgoing site, and two contracted
sites to the four oriented line displacements. The first outgoing
site is fixed at zero. All four positions are on the common lift. -/
@[expose] def physicalT3_uvPinnedOutgoingEquiv (y : Fin 4 → Pt) :
    (Fin 4 → Pt) ≃ (Fin 4 → Pt) where
  toFun x := ![x 0 + y 0, x 1 - (x 0 + y 1), x 0 + y 2 - x 2, x 3 - (x 0 + y 3)]
  invFun p :=
    let t := p 0 - y 0
    ![t, p 1 + (t + y 1), t + y 2 - p 2, p 3 + (t + y 3)]
  left_inv x := by
    funext i
    fin_cases i <;> simp
  right_inv p := by
    funext i
    fin_cases i <;> simp

private theorem pinnedPairWeight_le (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (x : Pt) :
    jetPositionWeight κ s ![0, x] ≤ firstIntegrationSpatialWeight (κ * Real.sqrt s) x := by
  have hd : (jetPositionDiameter ![(0 : Pt), x] : ℝ) ≤ firstIntegrationLatticeLength x := by
    have hn : ‖rgIntegerDisplacement x‖ ≤ firstIntegrationLatticeLength x := by
      simpa only [rgIntegerDisplacement, firstIntegrationLatticeLength] using
        (momentumProductNorm_le ((x.1 : ℝ), (x.2 : ℝ)))
    change ((Finset.univ.sup (fun ij : Fin 2 × Fin 2 =>
      ‖rgIntegerDisplacement (![0,x] ij.1 - ![0,x] ij.2)‖₊) : NNReal) : ℝ) ≤ _
    have hnon : 0 ≤ firstIntegrationLatticeLength x := momentumNorm_nonneg _
    rw [← Real.coe_toNNReal _ hnon, NNReal.coe_le_coe]
    apply Finset.sup_le
    rintro ⟨i, j⟩ _
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnon]
    change ‖rgIntegerDisplacement (![0,x] i - ![0,x] j)‖ ≤ _
    have hneg : rgIntegerDisplacement (-x) = -rgIntegerDisplacement x := by
      ext <;> simp [rgIntegerDisplacement]
    have hz : ‖rgIntegerDisplacement (0 : Pt)‖ ≤ firstIntegrationLatticeLength x := by
      simpa [rgIntegerDisplacement] using hnon
    fin_cases i <;> fin_cases j
    · change ‖rgIntegerDisplacement ((0 : Pt) - 0)‖ ≤ _
      rwa [sub_zero]
    · change ‖rgIntegerDisplacement ((0 : Pt) - x)‖ ≤ _
      rwa [zero_sub, hneg, norm_neg]
    · change ‖rgIntegerDisplacement (x - 0)‖ ≤ _
      rwa [sub_zero]
    · change ‖rgIntegerDisplacement (x - x)‖ ≤ _
      rwa [sub_self]
  unfold jetPositionWeight firstIntegrationSpatialWeight
  rw [Real.sqrt_mul hs, ← mul_assoc]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd)
    (mul_nonneg hκ (Real.sqrt_nonneg _)))

/-- The two surviving outgoing lines pay the relative jet weight
together with the span of their primitive slots. Pinning removes the
translation sum without discarding any of the four line masses. The
bound applies before the hard receiving projection. -/
theorem physicalT3_uvPinnedOutgoing_mass_le
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (y : Fin 4 → Pt) (f : Pt → ℝ) (hf : ∀ z, 0 ≤ f z) :
    let a := κ * Real.sqrt s
    let F (z : Pt) := firstIntegrationSpatialWeight a z * f z
    Summable F →
    let row (x : Fin 4 → Pt) := jetPositionWeight κ s ![0, x 1] *
      ∏ i, f (physicalT3_uvPinnedOutgoingEquiv y x i)
    Summable row ∧ (∑' x, row x) ≤
      firstIntegrationSpatialWeight a (y 1 - y 0) * (∑' z, F z) ^ 4 := by
  intro a F hF row
  let e := physicalT3_uvPinnedOutgoingEquiv y
  let C := firstIntegrationSpatialWeight a (y 1 - y 0)
  have hW (z : Pt) : 1 ≤ firstIntegrationSpatialWeight a z :=
    Real.one_le_exp (by unfold a; positivity)
  have hpoint (x : Fin 4 → Pt) :
      row x ≤ C * ∏ i, F (e x i) := by
    let p := e x
    have hx : x 1 = p 0 + p 1 + (y 1 - y 0) := by
      change _ = (x 0 + y 0) + (x 1 - (x 0+y 1)) + (y 1 - y 0)
      abel
    have hW' : jetPositionWeight κ s ![0, x 1] ≤
        C * ∏ i, firstIntegrationSpatialWeight a (p i) := by
      calc
        _ ≤ firstIntegrationSpatialWeight a (x 1) := pinnedPairWeight_le κ s hκ hs _
        _ ≤ (firstIntegrationSpatialWeight a (p 0) * firstIntegrationSpatialWeight a (p 1)) * C := by
          rw [hx]
          exact (firstIntegrationSpatialWeight_add_le a (by positivity) _ _).trans
            (mul_le_mul_of_nonneg_right (firstIntegrationSpatialWeight_add_le a (by positivity) _ _)
              (Real.exp_nonneg _))
        _ ≤ _ := by
          rw [Fin.prod_univ_four, mul_comm C]
          rw [mul_assoc (firstIntegrationSpatialWeight a (p 0) *
            firstIntegrationSpatialWeight a (p 1))]
          exact mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
              (one_le_mul_of_one_le_of_one_le (hW (p 2)) (hW (p 3)))) (Real.exp_nonneg _)
    simpa only [row, F, Finset.prod_mul_distrib, mul_assoc] using
      mul_le_mul_of_nonneg_right hW' (Finset.prod_nonneg fun i _ => hf (p i))
  have hF₀ (z : Pt) : 0 ≤ F z := mul_nonneg (Real.exp_nonneg _) (hf z)
  obtain ⟨hprod, hmass⟩ := Interface.interfaceGas_tsum_finPi_prod 4 (fun _ => Pt)
    (fun _ => F) (fun _ => hF.congr fun z => (Real.norm_of_nonneg (hF₀ z)).symm)
  have hprods : Summable (fun p : Fin 4 → Pt => ∏ i, F (p i)) :=
    hprod.congr fun p => Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hF₀ (p i))
  have hb : Summable (fun x => C * ∏ i, F (e x i)) := (e.summable_iff.mpr hprods).mul_left C
  have hr : Summable row := hb.of_nonneg_of_le
    (fun x => mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ => hf _)) hpoint
  refine ⟨hr, (hr.tsum_le_tsum hpoint hb).trans_eq ?_⟩
  rw [tsum_mul_left, e.tsum_eq (fun x : Fin 4 → Pt => ∏ i, F (x i))]
  simp only [hmass, Finset.prod_const, Finset.card_univ, Fintype.card_fin, C]

private theorem zeroImageLine_norm {T : RGTorusShape} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (r : ℝ) (c : Fin 2) (x z : Pt) :
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let rB := r / Real.sqrt cut.cutoff.d.val
    let rW := r * Real.sqrt cut.cutoff.d.val
    ‖physicalT3OuterSiteLine (T := T) cut y r c (torusFirstStepModeCoordinates.symm x)
      (torusFirstStepModeCoordinates.symm z) 0‖ =
      (‖physicalT3OuterOutgoingSiteUnit T y rB rW (decide (c = 0))‖ *
        (if c = 0 then |rB| else |rW|)) * ‖f (if c = 0 then z - x else x - z)‖ := by
  intro f rB rW
  by_cases hc : c = 0 <;>
    simp [physicalT3OuterSiteLine, physicalTorusOuterOutgoingImage, hc, norm_inv,
      torusFirstStepOrientationCharacter_norm, ← map_sub, f, rB, rW, abs_div, mul_assoc]

/-- The actual zero-image UV lines with two black and two white slots
satisfy the lifted pin estimate, with the physical field units
cancelled in pairs. The remaining amplitude bound can include a
marked BBF change and the complete shell contraction. -/
theorem physicalT3_uvPinnedZeroImageRow_mass_le_of_factorBound
    (T : RGTorusShape) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ) (hr : r ≠ 0)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (p : Fin 4 → Pt) (A : (Fin 4 → Pt) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ x, ‖A x‖ ≤ M) :
    let a := κ * Real.sqrt s
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let g (z : Pt) := firstIntegrationSpatialWeight a z * ‖f z‖
    Summable g →
    let c : Fin 4 → Fin 2 := ![1,0,1,0]
    let z (x : Fin 4 → Pt) : Fin 4 → Pt := ![0,x 1,x 2,x 3]
    let row (x : Fin 4 → Pt) := A x * ∏ i, physicalT3OuterSiteLine (T := T) cut y r (c i)
      (torusFirstStepModeCoordinates.symm (x 0 + p i)) (torusFirstStepModeCoordinates.symm (z x i)) 0
    let mass x := jetPositionWeight κ s ![0,x 1] * ‖row x‖
    Summable mass ∧ (∑' x, mass x) ≤
      M * (firstIntegrationSpatialWeight a (p 1 - p 0) * (∑' z, g z) ^ 4) := by
  intro a f g hg c z row mass
  let rB := r / Real.sqrt cut.cutoff.d.val
  let rW := r * Real.sqrt cut.cutoff.d.val
  let fB := ‖physicalT3OuterOutgoingSiteUnit T y rB rW true‖ * |rB|
  let fW := ‖physicalT3OuterOutgoingSiteUnit T y rB rW false‖ * |rW|
  have hd : 0 < Real.sqrt cut.cutoff.d.val := Real.sqrt_pos.mpr cut.cutoff.d.property
  have hu : fB * fW = 1 :=
    physicalT3_outerOutgoing_colourPair_norm T y (div_ne_zero hr hd.ne') (mul_ne_zero hr hd.ne')
  let e := physicalT3_uvPinnedOutgoingEquiv p
  let P (x : Fin 4 → Pt) := jetPositionWeight κ s ![0,x 1] * ∏ i, ‖f (e x i)‖
  have hline (x : Fin 4 → Pt) :
      ‖row x‖ = ‖A x‖ * ∏ i, ‖f (e x i)‖ := by
    simp only [row, norm_mul, norm_prod]
    congr 1
    simp only [Fin.prod_univ_four, zeroImageLine_norm]
    change fW * ‖f (x 0 + p 0 - 0)‖ * (fB * ‖f (x 1 - (x 0 + p 1))‖) *
      (fW * ‖f (e x 2)‖) * (fB * ‖f (e x 3)‖) =
        ‖f (e x 0)‖ * ‖f (e x 1)‖ * ‖f (e x 2)‖ * ‖f (e x 3)‖
    rw [sub_zero]
    change fW * ‖f (e x 0)‖ * (fB * ‖f (e x 1)‖) *
      (fW * ‖f (e x 2)‖) * (fB * ‖f (e x 3)‖) = _
    calc
      _ = (fB * fW)^2 * (‖f (e x 0)‖ * ‖f (e x 1)‖ * ‖f (e x 2)‖ * ‖f (e x 3)‖) := by ring
      _ = _ := by rw [hu, one_pow, one_mul]
  have hdom (x : Fin 4 → Pt) : mass x ≤ M * P x := by
    rw [show mass x = _ * ‖row x‖ from rfl, hline]
    change _ ≤ M * (_ * _)
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA x)
      (Finset.prod_nonneg fun i _ => norm_nonneg _)) (Real.exp_nonneg _)
  obtain ⟨hP, hbound⟩ := physicalT3_uvPinnedOutgoing_mass_le κ s hκ hs p (fun z => ‖f z‖)
    (fun _ => norm_nonneg _) hg
  have hPm : Summable (fun x => M * P x) := hP.mul_left _
  have hmass := hPm.of_nonneg_of_le (fun x =>
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg (row x))) hdom
  refine ⟨hmass, (hmass.tsum_le_tsum hdom hPm).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hbound hM

end TiltedIsing.Impl.RG.Packet3

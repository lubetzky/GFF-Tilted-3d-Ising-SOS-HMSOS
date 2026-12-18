-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionMoments
import Mathlib.Tactic

/-! # Multiply the compensated labelled moments before the next Gaussian evaluation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped Topology

/-- In the twice labelled algebra, a scalar factor can be moved through
the correction functional. The opposite copies of the quadratic insertion
cancel in the outer exponent. -/
theorem vacuumPlanarSpatial_labelledMoment_compensatedProduct
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [NormedAlgebra ℚ B] [CompleteSpace B]
    (ε : B →ₐ[ℂ] ℂ) (hε : Continuous ε) (F : B →L[ℂ] B) :
    let ι := Algebra.ofId ℂ B
    let π := vacuumPlanarSpatial_labelledAlgMap (ι.comp ε)
    let jε := vacuumPlanarSpatial_labelledAlgMap ε
    let jι := vacuumPlanarSpatial_labelledAlgMap ι
    ∀ (Y Q a b j : VacuumPlanarSpatialLabelledJet B),
      Commute (a-j) j →
      jε b = 0 →
      Y = π Y * NormedSpace.exp (a-j) →
      Q = π Q * NormedSpace.exp b →
      Q = vacuumPlanarSpatial_labelledMap F.toLinearMap (NormedSpace.exp a) →
      let Z := vacuumPlanarSpatial_labelledMap F.toLinearMap (Y * NormedSpace.exp j)
      Z = π Z * NormedSpace.exp b := by
  intro ι π jε jι Y Q a b j hComm hb hY hQ hE Z
  have hπ (X : VacuumPlanarSpatialLabelledJet B) : π X = jι (jε X) := rfl
  have hεI (x : VacuumPlanarSpatialLabelledJet ℂ) : jε (jι x) = x := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> exact ε.commutes _
  have hExp : jε (NormedSpace.exp b) = 1 := by
    let eL : B →L[ℂ] ℂ := ⟨ε.toLinearMap,hε⟩
    have hc : Continuous jε := (vacuumPlanarSpatial_labelledContinuousMap eL).continuous
    rw [NormedSpace.map_exp _ hc, hb, NormedSpace.exp_zero]
  have hZ : Z = jι (jε Y * jε Q) * NormedSpace.exp b := by
    change vacuumPlanarSpatial_labelledMap F.toLinearMap (Y * NormedSpace.exp j) = _
    conv_lhs => rw [hY]
    rw [mul_assoc, ← NormedSpace.exp_add_of_commute hComm, sub_add_cancel, hπ,
      vacuumPlanarSpatial_labelledMap_scalar_mul, ← hE]
    conv_lhs => rw [hQ]
    rw [← mul_assoc, hπ, ← map_mul jι]
  have hz : jε Z = jε Y * jε Q := by rw [hZ, map_mul, hExp, mul_one, hεI]
  rw [hπ, hz]
  exact hZ

/-- Evaluation of the outer and correction activity series commutes with
inserting the constant quadratic polynomial between the moments. -/
theorem vacuumPlanarSpatial_compensatedMoment_factor
    {A B K D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedRing K] [NormedAlgebra ℂ K] [CompleteSpace K]
    [NormedRing D] [NormOneClass D] [NormedAlgebra ℂ D] [NormedAlgebra ℚ D] [CompleteSpace D]
    (ε : D →ₐ[ℂ] ℂ) (hε : Continuous ε)
    (F : K →L[ℂ] D) (G : D →L[ℂ] D) (hF : F 1 = 1) (hG : G 1 = 1)
    (X : A → K) (x u v : A) (hX : AnalyticAt ℂ X x)
    (Y : B → D) (y a b : B) (hY : AnalyticAt ℂ Y y)
    (N M : ℕ) (hN : ∀ t, X t ^ N = 0) (hM : ∀ t, Y t ^ M = 0)
    (q : D) (hq : ∀ z, Commute q z) (Q : ℕ) (hQ : q ^ Q = 0)
    (compensator : D) (hCompensator : NormedSpace.exp q = compensator)
    (out : VacuumPlanarSpatialLabelledJet D) :
    let π := (Algebra.ofId ℂ D).comp ε
    let P₀ (r : ℕ) t := let L := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      F.toLinearMap (X t)) (r+1); L - π L
    let P₁ (r : ℕ) t := let L := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      G.toLinearMap (Y t)) (r+1); L - π L
    let J : VacuumPlanarSpatialLabelledJet D := ⟨⟨q,0⟩,⟨0,0⟩⟩
    let B₀ := vacuumPlanarSpatial_labelledJet Y y a b
    let L₀ r := vacuumPlanarSpatial_labelledJet (P₀ r) x u v
    let L₁ r := vacuumPlanarSpatial_labelledJet (P₁ r) y a b
    HasSum L₀ (B₀-J) → Summable (fun r => ‖L₀ r‖) →
    HasSum L₁ out → Summable (fun r => ‖L₁ r‖) →
    vacuumPlanarSpatial_labelledAlgMap ε out = 0 →
    let Z := vacuumPlanarSpatial_labelledJet (fun t => G (F (NormedSpace.exp (X t)) * compensator)) x u v
    Z = vacuumPlanarSpatial_labelledAlgMap π Z * NormedSpace.exp out := by
  intro π P₀ P₁ J B₀ L₀ L₁ hOut hOutAbs hCorr hCorrAbs hAug Z
  have hπ : Continuous π := continuous_algebraMap ℂ D |>.comp hε
  have hc (x y : D) : Commute (π x) y := Algebra.commutes (ε x) y
  let p (t : A) := F (NormedSpace.exp (X t))
  let P := vacuumPlanarSpatial_labelledJet p x u v
  have hP : P = vacuumPlanarSpatial_labelledAlgMap π P * NormedSpace.exp (B₀-J) :=
    vacuumPlanarSpatial_labelledActivity_moment_factor F hF π hπ hc X x u v hX
      N hN (B₀-J) hOutAbs hOut
  let S := vacuumPlanarSpatial_labelledJet (fun t => G (NormedSpace.exp (Y t))) y a b
  have hS : S = vacuumPlanarSpatial_labelledAlgMap π S * NormedSpace.exp out :=
    vacuumPlanarSpatial_labelledActivity_moment_factor G hG π hπ hc Y y a b hY
      M hM out hCorrAbs hCorr
  have hS' : S = vacuumPlanarSpatial_labelledMap G.toLinearMap (NormedSpace.exp B₀) :=
    vacuumPlanarSpatial_labelledJet_evaluatedMoment G Y y a b hY M hM
  have hComm : Commute (B₀-J) J :=
    (vacuumPlanarSpatial_labelledConstant_commute q hq (B₀-J)).symm
  have hJ : vacuumPlanarSpatial_labelledJet (fun _ => NormedSpace.exp q) x u v = NormedSpace.exp J :=
    (vacuumPlanarSpatial_labelledJet_exp_of_pow_eq_zero (fun _ => q) x u v analyticAt_const Q
      (fun _ => hQ)).trans (congrArg NormedSpace.exp (vacuumPlanarSpatial_labelledJet_const q x u v))
  have hp : AnalyticAt ℂ p x := (F.analyticAt _).comp
    ((NormedSpace.exp_analytic (𝕂 := ℂ) (X x)).comp hX)
  have hZ : Z = vacuumPlanarSpatial_labelledMap G.toLinearMap (P * NormedSpace.exp J) :=
    calc
      Z = vacuumPlanarSpatial_labelledJet (fun t => G (p t * NormedSpace.exp q)) x u v := by
        unfold Z p
        rw [hCompensator]
      _ = vacuumPlanarSpatial_labelledMap G.toLinearMap (P * NormedSpace.exp J) :=
        (vacuumPlanarSpatial_labelledJet_map G (fun t => p t * NormedSpace.exp q) x u v
          (hp.mul analyticAt_const)).trans
          (congrArg (vacuumPlanarSpatial_labelledMap G.toLinearMap)
            ((vacuumPlanarSpatial_labelledJet_mul p _ x u v hp analyticAt_const).trans
              (congrArg (P * ·) hJ)))
  rw [hZ]
  exact vacuumPlanarSpatial_labelledMoment_compensatedProduct ε hε G P S B₀ out J
    hComm hAug hP hS hS'

end TiltedIsing.Impl.RG.Packet3


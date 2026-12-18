-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledMap
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialStageProduct
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledActivity
import Mathlib.Analysis.Analytic.Constructions

/-! # The compensator between the two evaluated labelled moments -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped Topology RightActions

private theorem allWordLabelled_map_scalar_mul
    {D : Type*} [NormedRing D] [NormedAlgebra ℂ D]
    (F : D →L[ℂ] D) (m : ℕ) (a : AllWordLabelledJet ℂ m) (z : AllWordLabelledJet D m) :
    let ι := allWordLabelledJetAlgebraMap (Algebra.ofId ℂ D) m
    let G := allWordLabelledJetContinuousMap F m
    G (ι a * z) = ι a * G z := by
  induction m with
  | zero =>
    let a₀ : ℂ := a
    let z₀ : D := z
    change F (algebraMap ℂ D a₀ * z₀) = algebraMap ℂ D a₀ * F z₀
    simp only [← Algebra.smul_def,map_smul]
  | succ m ih =>
    let ι := allWordLabelledJetAlgebraMap (Algebra.ofId ℂ D) m
    let G := allWordLabelledJetContinuousMap F m
    apply TrivSqZeroExt.ext
    · exact ih a.fst z.fst
    · change G (ι a.fst*z.snd + ι a.snd*z.fst) = ι a.fst*G z.snd + ι a.snd*G z.fst
      rw [map_add,ih a.fst z.snd,ih a.snd z.fst]

private theorem allWordLabelled_map_scalar_section
    {D : Type*} [NormedRing D] [NormedAlgebra ℂ D]
    (ε : D →ₐ[ℂ] ℂ) (m : ℕ) (a : AllWordLabelledJet ℂ m) :
    allWordLabelledJetAlgebraMap ε m
      (allWordLabelledJetAlgebraMap (Algebra.ofId ℂ D) m a) = a := by
  induction m with
  | zero => exact ε.commutes a
  | succ m ih => exact TrivSqZeroExt.ext (ih a.fst) (ih a.snd)

private theorem allWordLabelled_map_scalar_projection
    {D : Type*} [NormedRing D] [NormedAlgebra ℂ D]
    (ε : D →ₐ[ℂ] ℂ) (m : ℕ) (a : AllWordLabelledJet D m) :
    allWordLabelledJetAlgebraMap ((Algebra.ofId ℂ D).comp ε) m a =
      allWordLabelledJetAlgebraMap (Algebra.ofId ℂ D) m (allWordLabelledJetAlgebraMap ε m a) := by
  induction m with
  | zero => rfl
  | succ m ih => exact TrivSqZeroExt.ext (ih a.fst) (ih a.snd)

/-- Insert the actual compensator between two evaluated moments. Their
scalar augmentations multiply and the corrected positive factor keeps
its full labelled coefficients. -/
theorem allWordLabelledMoment_compensatedProduct
    {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (ε : D →ₐ[ℂ] ℂ) (hε : Continuous ε) (F : D →L[ℂ] D) (m : ℕ) :
    let ι := Algebra.ofId ℂ D
    let π := allWordLabelledJetAlgebraMap (ι.comp ε) m
    let jε := allWordLabelledJetAlgebraMap ε m
    let jι := allWordLabelledJetAlgebraMap ι m
    let G := allWordLabelledJetContinuousMap F m
    ∀ (Y Q a b j : AllWordLabelledJet D m),
      Commute (a-j) j →
      jε b = 0 →
      Y = π Y * NormedSpace.exp (a-j) →
      Q = π Q * NormedSpace.exp b →
      Q = G (NormedSpace.exp a) →
      let Z := G (Y * NormedSpace.exp j)
      Z = π Z * NormedSpace.exp b := by
  intro ι π jε jι G Y Q a b j hComm hb hY hQ hE Z
  letI allWordJetRationalD : NormedAlgebra ℚ (AllWordLabelledJet D m) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  letI allWordJetRationalC : NormedAlgebra ℚ (AllWordLabelledJet ℂ m) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hπ (z : AllWordLabelledJet D m) : π z = jι (jε z) :=
    allWordLabelled_map_scalar_projection ε m z
  have hExp : jε (NormedSpace.exp b) = 1 := by
    have hc : Continuous jε := allWordLabelledJetAlgebraMap_continuous ε hε m
    rw [NormedSpace.map_exp _ hc,hb,NormedSpace.exp_zero]
  have hZ : Z = jι (jε Y * jε Q) * NormedSpace.exp b := by
    change G (Y * NormedSpace.exp j) = _
    conv_lhs => rw [hY]
    rw [mul_assoc,← NormedSpace.exp_add_of_commute hComm,sub_add_cancel,hπ]
    rw [allWordLabelled_map_scalar_mul F m (jε Y) (NormedSpace.exp a),← hE]
    conv_lhs => rw [hQ]
    rw [← mul_assoc,hπ,← map_mul jι]
  have hz : jε Z = jε Y * jε Q := by
    rw [hZ,map_mul,hExp,mul_one,allWordLabelled_map_scalar_section ε m]
  rw [hπ,hz]
  exact hZ

private theorem allWordLabelledJet_constant_commute
    {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (x : X) (m : ℕ) (v : Fin m → X) (c : D) (hc : ∀ z, Commute c z)
    (z : AllWordLabelledJet D m) :
    Commute (allWordLabelledJet x m v (fun _ : X => c)) z := by
  induction m with
  | zero => exact hc z
  | succ m ih =>
    let C := allWordLabelledJet x m (Fin.init v) (fun _ : X => c)
    have hC : allWordLabelledJet x (m+1) v (fun _ : X => c) =
        (⟨C,0⟩ : TrivSqZeroExt (AllWordLabelledJet D m) (AllWordLabelledJet D m)) := by
      apply TrivSqZeroExt.ext
      · rfl
      · simpa only [allWordLabelledJet,fderiv_const_apply,zero_apply,TrivSqZeroExt.snd_mk]
          using allWordLabelledJet_zero (B := D) x m (Fin.init v)
    rw [hC]
    apply TrivSqZeroExt.ext
    · exact (ih (Fin.init v) z.fst).eq
    · change C*z.snd + 0*z.fst = z.fst*0 + z.snd*C
      simpa only [zero_mul,mul_zero,add_zero,zero_add] using (ih (Fin.init v) z.snd).eq

/-- Evaluate the two activity series on the same labelled source
variables, keeping the quadratic compensator between the two Gaussian
maps. This step uses their connected-order sums and absolute mass on
the finite section. -/
theorem allWord_compensatedMoment_factor_of_activityMass
    {X B D : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormedRing D] [NormOneClass D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (ε : D →ₐ[ℂ] ℂ) (hε : Continuous ε)
    (F : B →L[ℂ] D) (G : D →L[ℂ] D) (hF : F 1 = 1) (hG : G 1 = 1)
    (X₀ : X → B) (X₁ : X → D) (x : X) (m : ℕ) (v : Fin m → X)
    (hX₀ : AnalyticAt ℂ X₀ x) (hX₁ : AnalyticAt ℂ X₁ x)
    (N₀ N₁ : ℕ) (hN₀ : ∀ t, X₀ t^N₀ = 0) (hN₁ : ∀ t, X₁ t^N₁ = 0)
    (q : D) (hq : ∀ z, Commute q z) (Nq : ℕ) (hNq : q^Nq = 0)
    (qValue : D) (hValue : NormedSpace.exp q = qValue)
    (out : AllWordLabelledJet D m) :
    let π := (Algebra.ofId ℂ D).comp ε
    let log₀ t := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F.toLinearMap (X₀ t))
    let log₁ t := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries G.toLinearMap (X₁ t))
    let P₀ (r : ℕ) t := log₀ t (r+1) - π (log₀ t (r+1))
    let P₁ (r : ℕ) t := log₁ t (r+1) - π (log₁ t (r+1))
    let J := allWordLabelledJet x m v (fun _ : X => q)
    let A := allWordLabelledJet x m v X₁
    let L₀ r := allWordLabelledJet x m v (P₀ r)
    let L₁ r := allWordLabelledJet x m v (P₁ r)
    HasSum L₀ (A-J) → Summable (fun r => ‖L₀ r‖) →
    HasSum L₁ out → Summable (fun r => ‖L₁ r‖) →
    allWordLabelledJetAlgebraMap ε m out = 0 →
    let Z := allWordLabelledJet x m v
      (fun t => G (F (NormedSpace.exp (X₀ t)) * qValue))
    Z = allWordLabelledJetAlgebraMap π m Z * NormedSpace.exp out := by
  intro π log₀ log₁ P₀ P₁ J A L₀ L₁ hOut hOutAbs hCorr hCorrAbs hAug Z
  have hπ : Continuous π := (continuous_algebraMap ℂ D).comp hε
  have hCentral (z t : D) : Commute (π z) t := Algebra.commutes (ε z) t
  let p (t : X) := F (NormedSpace.exp (X₀ t))
  let Y := allWordLabelledJet x m v p
  let Q := allWordLabelledJet x m v (fun t => G (NormedSpace.exp (X₁ t)))
  have hY : Y = allWordLabelledJetAlgebraMap π m Y * NormedSpace.exp (A-J) :=
    allWordLabelledActivity_moment_factor F hF π hπ hCentral x m v X₀ hX₀ N₀ hN₀
      (A-J) hOutAbs hOut
  have hQ : Q = allWordLabelledJetAlgebraMap π m Q * NormedSpace.exp out :=
    allWordLabelledActivity_moment_factor G hG π hπ hCentral x m v X₁ hX₁ N₁ hN₁
      out hCorrAbs hCorr
  have hExp₁ : AnalyticAt ℂ (fun t => NormedSpace.exp (X₁ t)) x :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (X₁ x)).comp hX₁
  have hQ' : Q = allWordLabelledJetContinuousMap G m (NormedSpace.exp A) :=
    (allWordLabelledJet_map G x m v _ hExp₁).trans
      (congrArg (allWordLabelledJetContinuousMap G m)
        (allWordLabelledJet_exp_of_pow_eq_zero x m v X₁ hX₁ N₁ hN₁))
  have hComm : Commute (A-J) J :=
    (allWordLabelledJet_constant_commute x m v q hq (A-J)).symm
  have hJ : allWordLabelledJet x m v (fun _ : X => qValue) = NormedSpace.exp J := by
    rw [← hValue]
    exact allWordLabelledJet_exp_of_pow_eq_zero x m v (fun _ => q) analyticAt_const Nq (fun _ => hNq)
  have hp : AnalyticAt ℂ p x := (F.analyticAt _).comp
    ((NormedSpace.exp_analytic (𝕂 := ℂ) (X₀ x)).comp hX₀)
  have hZ : Z = allWordLabelledJetContinuousMap G m (Y * NormedSpace.exp J) :=
    (allWordLabelledJet_map G x m v (fun t => p t * qValue)
      (hp.mul analyticAt_const)).trans
      (congrArg (allWordLabelledJetContinuousMap G m)
        ((allWordLabelledJet_mul x m v p (fun _ => qValue) hp analyticAt_const).trans
          (congrArg (Y * ·) hJ)))
  rw [hZ]
  exact allWordLabelledMoment_compensatedProduct ε hε G m Y Q A out J
    hComm hAug hY hQ hQ'

end TiltedIsing.Impl.RG.Packet3


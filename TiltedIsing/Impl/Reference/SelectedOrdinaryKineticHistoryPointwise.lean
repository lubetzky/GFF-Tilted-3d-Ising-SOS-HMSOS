-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
public import TiltedIsing.Impl.Reference.SelectedCenteredPinnedHistory
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedCenteredRestoredLine
import all TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import Mathlib.Tactic

/-! # Signed plane limit of the ordinary kinetic integrand -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A single reflected-mode pair is eventually retained at fixed
positive shell radius. The four tests therefore use the same cutoff. -/
theorem eventually_nativeKineticModes (D : AdaptedInfraredCutoffData) :
    ∀ᶠ L : ℝ in atTop,
      ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
        n ∈ irModes (packet7InitialRadius D) L := by
  let N : Finset (ℤ × ℤ) := {(0,0), (0,-1), (-1,0), (-1,-1)}
  exact N.eventually_all.mpr fun n _ => wardKinetic_mode_eventually _ (packet7Radius_pos D) n

/-- The exact area-normalized kinetic probe has a signed
displacement-moment limit on the actual two retained fields. -/
theorem tendsto_nativeKineticTestTwo_retainedPair_area
    (D : AdaptedInfraredCutoffData) (β : Fin 2 → Bool × Bool) (y : Fin 2 → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let s := c/2
    let Q := packet7C3Parameters D
    let a : ℝ := (Real.sqrt (s^3 * Q.sqrtDisc))⁻¹
    Tendsto (fun L : ℝ => (((s*L : ℝ) : ℂ)^2) * nativeKineticTestTwo c L
      (ExteriorAlgebra.ιMulti ℂ 2 (fun i =>
        packet7C3RetainedPositionProbe c L (s*L) a (β i) (y i)))) atTop
      (𝓝 (if (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
              (β 0 = (true, false) ∧ β 1 = (true, true)) then
            (Q.sqrtDisc : ℂ) * (Complex.I * ((y 1 - y 0).2 : ℂ))
          else 0)) := by
  intro c s Q a
  let δ := y 1 - y 0
  let good := (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
    (β 0 = (true, false) ∧ β 1 = (true, true))
  have hs : 0 < s := half_pos (packet7Radius_pos D)
  have hEq : ∀ᶠ L : ℝ in atTop,
      (if good then (Q.sqrtDisc : ℂ) * nativeKineticPhaseTwo (s*L) δ else 0) =
        (((s*L : ℝ) : ℂ)^2) * nativeKineticTestTwo c L
          (ExteriorAlgebra.ιMulti ℂ 2 (fun i =>
            packet7C3RetainedPositionProbe c L (s*L) a (β i) (y i))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_nativeKineticModes D] with L hL hn
    exact (nativeKineticTestTwo_retainedPair_area D hL hn β y).symm
  apply Tendsto.congr' hEq
  change Tendsto (fun L => if good then (Q.sqrtDisc : ℂ) * nativeKineticPhaseTwo (s*L) δ else 0)
    atTop (𝓝 (if good then (Q.sqrtDisc : ℂ) * (Complex.I * (δ.2 : ℂ)) else 0))
  by_cases h : good
  · simp only [ite_eq_left h]
    exact ((tendsto_nativeKineticPhaseTwo δ).comp (tendsto_id.const_mul_atTop hs)).const_mul _
  · simp only [ite_eq_right h]
    exact tendsto_const_nhds

/-- The tested ordinary history retains both outgoing fields and the
original Wick history. Its probe reads the undivided kinetic stencil. -/
@[expose] noncomputable def nativeOrdinaryKineticHistoryTest
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
  let c := packet7InitialRadius D
  let s := c/2
  let T := s*L
  let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let pos k := y (pick k).1 (.inl (pick k).2)
  let C := Matrix.of fun p q => ∑ l,
    packet7C3RetainedPositionProbe c L T a (χ p,true) (pos (.inl p)) (phiIdx l false) *
      nativeReceivingCovariance D g L j l *
      packet7C3RetainedPositionProbe c L T a (ψ q,false) (pos (.inr (.inl q))) (phiIdx l true)
  let R := nativeKineticTestTwo c L (ExteriorAlgebra.ιMulti ℂ 2
    (fun l => packet7C3RetainedPositionProbe c L T a (β l) (pos (.inr (.inr l)))))
  let bv p := (pick (.inl p)).1
  let wv q := (pick (.inr (.inl q))).1
  R * ((∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S bv wv C p H).det) * contractionCovarianceProduct C H)

/-- At fixed positions the entire signed ordinary kinetic integrand
has a plane limit. The retained kinetic moment multiplies the same
interpolation determinant and tree lines. -/
theorem tendsto_nativeOrdinaryKineticHistoryTest_area
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ < 1)
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let Q := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s := c/2
    let pos k := y (pick k).1 (.inl (pick k).2)
    let C := Matrix.of fun p q =>
      let k : ℤˣ := if χ p then 1 else -1
      let F := Q.shellMultiplier c j (nativeStepRatio D g j) k
      let d := s⁻¹ • (pos (.inr (.inl q)) - pos (.inl p))
      if χ p = ψ q then -(Q.sqrtDisc : ℂ) / (s : ℂ) * shellInverseFourierInterpolation F d else 0
    let R := if (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
        (β 0 = (true, false) ∧ β 1 = (true, true)) then
      (Q.sqrtDisc : ℂ) * (Complex.I * ((pos (.inr (.inr 1)) - pos (.inr (.inr 0))).2 : ℂ))
      else 0
    let bv p := (pick (.inl p)).1
    let wv q := (pick (.inr (.inl q))).1
    Tendsto (fun L : ℝ => ((s*L : ℝ) : ℂ)^2 *
      nativeOrdinaryKineticHistoryTest D g L j S H pick χ ψ β y)
      atTop (𝓝 (R * ((∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S bv wv C p H).det) * contractionCovarianceProduct C H))) := by
  classical
  intro Q c s pos C R bv wv
  let a : ℂ := (Real.sqrt (s^3 * Q.sqrtDisc) : ℂ)⁻¹
  let K (L : ℝ) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
    packet7C3RetainedPositionProbe c L (s*L) a (χ p,true) (pos (.inl p)) (phiIdx l false) *
      nativeReceivingCovariance D g L j l *
      packet7C3RetainedPositionProbe c L (s*L) a (ψ q,false) (pos (.inr (.inl q))) (phiIdx l true)
  let O (L : ℝ) := ((s*L : ℝ) : ℂ)^2 * nativeKineticTestTwo c L
    (ExteriorAlgebra.ιMulti ℂ 2
      (fun i => packet7C3RetainedPositionProbe c L (s*L) a (β i) (pos (.inr (.inr i)))))
  have hK (p q : Fin m) :
      Tendsto (fun L => K L p q) atTop (𝓝 (C p q)) := by
    simpa only [C, K, c, s, Q, a, Matrix.of_apply, ite_self, zero_mul, zero_add, add_zero, mul_one] using
      tendsto_nativeCenteredRetainedProbe_contract D g 1 j hz 0 0 (χ p) (ψ q)
        (pos (.inl p)) (pos (.inr (.inl q)))
  have hK' : Tendsto (fun L => fun p q => K L p q) atTop (𝓝 (fun p q => C p q)) :=
    tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr (hK p)
  have hO : Tendsto O atTop (𝓝 R) := by
    simpa only [O, R, Complex.ofReal_inv, Function.comp_apply] using
      tendsto_nativeKineticTestTwo_retainedPair_area D β (pos ∘ Sum.inr ∘ Sum.inr)
  let J (M : Fin m → Fin m → ℂ) :=
    (∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S bv wv (Matrix.of M) p H).det)
  let P (M : Fin m → Fin m → ℂ) := contractionCovarianceProduct (Matrix.of M) H
  have hJ : Continuous J := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i k
    unfold wickResidualMatrix
    exact (Complex.continuous_ofReal.comp
      (((continuous_forestInterpolation (wickSpanningTrees_isTree hS).isAcyclic _ _).comp
        (continuous_forestEdgeParameters _ _ S)).comp continuous_snd)).mul
        ((continuous_apply_apply (ρ := fun (_ _ : Fin m) => ℂ)
          (contractionResidualBlack H i) (contractionResidualWhite H k)).comp continuous_fst)
  have hP : Continuous P :=
    referenceUV_continuous_covarianceProduct Matrix.of
      (fun i k => (continuous_apply k).comp (continuous_apply i)) H
  have ht := hO.mul (((hJ.tendsto _).comp hK').mul ((hP.tendsto _).comp hK'))
  refine ht.congr fun L => ?_
  change O L * _ = _
  dsimp only [O, Function.comp_apply]
  rw [mul_assoc]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1

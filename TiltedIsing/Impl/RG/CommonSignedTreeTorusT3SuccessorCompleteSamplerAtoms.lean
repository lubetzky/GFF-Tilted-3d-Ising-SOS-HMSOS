-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompleteSampler
import Mathlib.Tactic

/-! # Singleton preparation at finite receiving windows -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

private theorem symbolPhase_eq_prod_charges
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) (x : Fin 2 → ℤ × ℤ) :
    jetSymbolPhase α q x = ∏ b, finiteVolumeJetChargeCharacter (α b) (q b) (x b) := by
  simp only [jetSymbolPhase, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro b _
  rw [← Complex.ofReal_mul]
  rfl

/-- The Fourier synthesis at one receiving pair is the product of the
actual site slots, with the charged phase of each absolute lift. This
holds for the inherited word, the differentiated samples and the local. -/
theorem singletonReceivingCoefficient_eq_siteSlots {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (e : CoefficientRgEdge) (α : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex)
    (x : Fin 2 → ℤ × ℤ) (y : Fin 2 → Q[T]) :
    let X b := x b + anchor e
    let τ := G.flavorTwist (physicalNativeShellChart A)
    singletonReceivingCoefficient G A k z e α y
      (fun q => jetSymbolPhase α q x * jetWordMultiplier α m q) =
      (∏ b, absoluteSitePhase τ (α b) (X b)) *
        ∏ b, physicalT3PreparedSiteSlot G A k z
          ((α b, m b), QuotientAddGroup.mk (X b)) (y b) := by
  intro X τ
  have hτ (v : Fin 2) (u : ℤ × ℤ) : ‖τ v u‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one (physicalNativeShellChart A).shell.p (physicalTorusBoundary G)
      (fun u => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]) v u
  unfold singletonReceivingCoefficient
  simp only [physicalT3PreparedSiteSlot, Finset.mul_sum, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro χ _
  let q := singletonGridMomentum G A α χ
  let C b := finiteVolumeJetChargeCharacter (α b) (q b)
  have hcharge (b : Fin 2) : C b (anchor e) * C b (x b) =
      absoluteSitePhase τ (α b) (X b) *
        finiteVolumeBBFCharge (α b) (χ b) (QuotientAddGroup.mk (X b)) := by
    rw [mul_comm, ← AddChar.map_add_eq_mul]
    exact chargedAbsoluteSite_eq_quotient τ hτ (α b) (χ b) (X b)
  simp only [singletonReceivingMultiplier, symbolPhase_eq_prod_charges, jetWordMultiplier,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b _
  change (_ * _ * _) * (C b (anchor e) * (C b (x b) * _)) = _
  rw [show C b (anchor e) * (C b (x b) * jetLegMultiplier (α b) (m b) (q b)) =
    (C b (anchor e) * C b (x b)) * jetLegMultiplier (α b) (m b) (q b) from (mul_assoc _ _ _).symm,
    hcharge, sub_eq_add_neg, AddChar.map_add_eq_mul]
  dsimp only [q, singletonGridMomentum]
  ring

/-- Finite singleton compatibility on an arbitrary primitive and receiving
window. The independent evaluator tests the complete remainder and
its prescribed local on each retained primitive. On the right are the
inherited word, the signed full-row correction, and the local insertion.
The same primitive amplitude and single field conversion apply on
both sides. -/
theorem singletonPreparationCutoff_eq_atomSum {T : RGTorusShape} {P : Type*}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (e : CoefficientRgEdge) (F : Finset P)
    (α : P → Fin 2 → Fin 4) (x : P → Fin 2 → ℤ × ℤ) (b : P → ℂ)
    (W : P → Finset (Fin 2 → Q[T])) (I : Finset (Fin (2 * G.modes))) :
    let D := physicalNativeShellChart A
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let receive p y s := singletonReceivingCoefficient G A k z e (α p) y s
    let row p q := singletonSampledRemainder D.shell k (α p) q (x p)
    let carry p q := jetSymbolPhase (α p) q (x p)
    let coord p (y : Fin 2 → Q[T]) := (monomialBasis G.modes).coord I
      (ExteriorAlgebra.ιMulti ℂ 2 (fun t =>
        physicalT3SiteGenerator G A ((α p t, JetMultiIndex.zero), y t)))
    (∑ p ∈ F, ∑ y ∈ W p, (b p * receive p y (row p) + b p * receive p y (fun _ => 1)) *
      coord p y) =
      ∑ p ∈ F, ∑ y ∈ W p,
        (b p * receive p y (carry p) +
          b p * receive p y (fun q => row p q - carry p q) +
          b p * receive p y (fun _ => 1)) * coord p y := by
  intro D receive row carry coord
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro y _
  have hsub : receive p y (fun q => row p q - carry p q) =
      receive p y (row p) - receive p y (carry p) := by
    simp only [receive, singletonReceivingCoefficient, mul_sub, Finset.sum_sub_distrib]
  rw [hsub]
  ring

/-- The same receiving selection may be applied after restoring the
direct carry. This equality uses the complete symbol identity at each
active Fourier pair before exterior collection. -/
theorem singletonPreparationCutoff_eq_carry {T : RGTorusShape} {P : Type*}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (e : CoefficientRgEdge) (F : Finset P)
    (α : P → Fin 2 → Fin 4) (x : P → Fin 2 → ℤ × ℤ) (b : P → ℂ)
    (W : P → Finset (Fin 2 → Q[T])) (I : Finset (Fin (2 * G.modes))) :
    let D := physicalNativeShellChart A
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let receive p y s := singletonReceivingCoefficient G A k z e (α p) y s
    let row p q := singletonSampledRemainder D.shell k (α p) q (x p)
    let carry p q := jetSymbolPhase (α p) q (x p)
    let coord p (y : Fin 2 → Q[T]) := (monomialBasis G.modes).coord I
      (ExteriorAlgebra.ιMulti ℂ 2 (fun t =>
        physicalT3SiteGenerator G A ((α p t, JetMultiIndex.zero), y t)))
    (∑ p ∈ F, ∑ y ∈ W p, (b p * receive p y (row p) + b p * receive p y (fun _ => 1)) *
      coord p y) =
      ∑ p ∈ F, ∑ y ∈ W p, b p * receive p y (carry p) * coord p y := by
  intro D receive row carry coord
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_add]
  exact congrArg (fun r => b p * r * coord p y)
    (singletonReceivingCoefficient_sampled_add_local G A k z e (α p) (x p) y)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor


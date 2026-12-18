-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedRowIdentity
import Mathlib.Tactic

/-! # Absolute summability of the one-source Wick rows

The plane size data of the untrimmed one-source family (carried rows and Wick rows, rescaled by the
outgoing density) gives both absolute summability premises of
`hasSum_markedWick_labels`, through the row identity
`planeTerm_factorial_eq_markedWickLabelSymbol`. One-source analogue of
`planeWickNorm_summable_of_coefficientSize`. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

/-- **Absolute summability of the one-source Wick rows.**  The plane size data of the untrimmed
one-source family rescaled by `b₀` gives the summability of the norms of the plane terms over the
retained subsets of each order and of the order-weighted norms over the orders, for the weights
`(r!)⁻¹`. -/
theorem planeWickNormDep_marked_summable
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (B : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (gc : ℂ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    [∀ m l, IsFiniteMeasure (U m l).variation] (b₀ : ℂ)
    (Up : ∀ m (l : I m), VectorMeasure ((Fin (labels.degree m l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hUp0 : ∀ l, Up 0 l = U 0 l)
    (hUp1 : ∀ l, Up 1 l = markedPush (nativePositionMarkedUntrimmedDegree labels)
      (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels (packet7C3SelectedChart B i) gc j U ℓ)
      (Sum.inl l))
    (hmass : ∀ a : NativePositionMarkedWickIndex labels,
      PlaneHistoryMass (packet7C3SelectedChart B i) gc j a.2.val 0
        (fun v => labels.directions _ (a.1.2 v)) (fun v => U _ (a.1.2 v)) 1)
    {n : ℕ} (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) ≤ R)
    (hsize : PlaneLabelSizeData (packet7C3SelectedChart B i)
      (nativePositionMarkedUntrimmedDegree labels) (nativePositionMarkedUntrimmedDirections labels)
      (markedPush (nativePositionMarkedUntrimmedDegree labels)
        (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels (packet7C3SelectedChart B i) gc j
          U ℓ)) R) :
    (∀ r : ℕ, Summable (fun ℓ : NativePositionShellTuple I 1 r =>
      planeWickNormDep B i j (ι := fun _ v => I (nativePositionTupleSector 1 v))
        (fun _ v => labels.degree (nativePositionTupleSector 1 v))
        (fun _ v => labels.colors (nativePositionTupleSector 1 v))
        (fun _ v => labels.directions (nativePositionTupleSector 1 v))
        (fun _ v => Up (nativePositionTupleSector 1 v)) gc
        (fun k => (packet7C3SeedPhysicalFactor (packet7C3SelectedChart B i) k : ℂ)) α u
        (0 : Fin (r + 1)) 1 ℓ)) ∧
    Summable (fun x : (Σ r : ℕ, NativePositionShellTuple I 1 r) =>
      ‖((Nat.factorial x.1 : ℂ)⁻¹)‖ *
        planeWickNormDep B i j (ι := fun _ v => I (nativePositionTupleSector 1 v))
          (fun _ v => labels.degree (nativePositionTupleSector 1 v))
          (fun _ v => labels.colors (nativePositionTupleSector 1 v))
          (fun _ v => labels.directions (nativePositionTupleSector 1 v))
          (fun _ v => Up (nativePositionTupleSector 1 v)) gc
          (fun k => (packet7C3SeedPhysicalFactor (packet7C3SelectedChart B i) k : ℂ)) α u
          (0 : Fin (x.1 + 1)) 1 x.2) := by
  classical
  set D := packet7C3SelectedChart B i with hD
  let M := markedPush (nativePositionMarkedUntrimmedDegree labels)
    (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels D gc j U ℓ)
  let c : ℕ → ℂ := fun k => (packet7C3SeedPhysicalFactor D k : ℂ)
  let rows (a : NativePositionMarkedWickIndex labels) : ℂ :=
    c (n + 2) * planeLabelTerm D (nativePositionMarkedUntrimmedDegree labels)
      (nativePositionMarkedUntrimmedColors labels) (nativePositionMarkedUntrimmedDirections labels)
      M (n + 2) (Sum.inr a) α u
  have hRow (a : NativePositionMarkedWickIndex labels) :
      ((Nat.factorial a.1.1 : ℂ)⁻¹) * planeTerm D gc j c (fun v => labels.colors _ (a.1.2 v))
        (fun v => Up _ (a.1.2 v)) (fun v => labels.directions _ (a.1.2 v)) α u 0 1 a.2.val =
      rows a :=
    planeTerm_factorial_eq_markedWickLabelSymbol D gc j hz labels U b₀ Up hUp0 hUp1 a (hmass a) α u
  let _ : ∀ ℓ, IsFiniteMeasure (M ℓ).variation := hsize.1
  have hAbs : Summable (fun a => ‖rows a‖) := by
    have hs := (hsize.2 (n + 2)).comp_injective
      (i := (Sum.inr : NativePositionMarkedWickIndex labels → I 1 ⊕ NativePositionMarkedWickIndex labels))
      Sum.inr_injective
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
      (hs.mul_left (‖c (n + 2)‖ * ((n + 2).factorial : ℝ)))
    dsimp only [rows, Function.comp]
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_planeLabelTerm_le D (nativePositionMarkedUntrimmedDegree labels)
        (nativePositionMarkedUntrimmedColors labels) (nativePositionMarkedUntrimmedDirections labels)
        M (n + 2) (Sum.inr a) α u hR hu) (norm_nonneg _)
  have hR' := ((summable_sigma_of_nonneg (fun a => norm_nonneg (rows a))).mp hAbs).2
  have hRsum : Summable (fun x : (Σ r : ℕ, NativePositionShellTuple I 1 r) =>
      ‖((Nat.factorial x.1 : ℂ)⁻¹)‖ *
        planeWickNormDep B i j (ι := fun _ v => I (nativePositionTupleSector 1 v))
          (fun _ v => labels.degree (nativePositionTupleSector 1 v))
          (fun _ v => labels.colors (nativePositionTupleSector 1 v))
          (fun _ v => labels.directions (nativePositionTupleSector 1 v))
          (fun _ v => Up (nativePositionTupleSector 1 v)) gc c α u (0 : Fin (x.1 + 1)) 1 x.2) := by
    convert hR' using 1
    funext x
    simp only [tsum_fintype, ← hRow, norm_mul, ← Finset.mul_sum, planeWickNormDep]
    congr!
  refine ⟨fun r => ?_, hRsum⟩
  have hFiber := (hRsum.sigma_factor r).mul_left (Nat.factorial r : ℝ)
  have hf : (Nat.factorial r : ℝ) ≠ 0 := by positivity
  simpa only [← mul_assoc, norm_inv, Complex.norm_natCast, mul_inv_cancel₀ hf, one_mul] using
    hFiber

end TiltedIsing.Impl.Reference.Packet7R1

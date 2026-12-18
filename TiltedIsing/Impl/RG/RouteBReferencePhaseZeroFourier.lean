-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePhaseZeroRun
public import TiltedIsing.Impl.RG.RouteBReferenceTaylorConsumers
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import Mathlib.Tactic

/-! # Conserving Fourier tests of the source seed -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- In phase-zero coordinates the original shell-zero Fourier test acts
directly on the prepared input at either retained Taylor order. -/
theorem packet8RouteBReferencePhaseZeroTaylorRun_prepared_hasSum
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (m f : ℕ) (hm : 1 ≤ m) (hm₂ : m ≤ 2) (r : Fin m → Fin 3)
    (a : Fin f → JetLeg)
    (hf : 2 ≤ f ∧ Even f ∧ InfraredBalancedLabels (fun i => (a i).1))
    (ha : ∀ i, (a i).2 = JetMultiIndex.zero)
    (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (q : Fin (f+m-1+1) → ℝ × ℝ) (hsum : ∑ i, q i = 0)
    (hq : ∀ i, ‖q i‖ ≤ routeBReferenceSlotRadius (physicalNativeShellChart A) f m hf.1 b i) :
    let G := physicalNativeShellChart A
    let α := packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a i).1)
    let s := nativeUVC3LatticeSlots f m hf.1
    let p := routeBReferenceFieldPerm (m := m) hf.1
    let W π χ := routeBReferenceUVMeasure G g V f m hf.1 χ (α ∘ π) (hfin f m hf.1 χ (α ∘ π))
    (∀ (π : Equiv.Perm (Fin f)) χ k, ∀ᵐ x ∂(V f m hf.1 χ (α ∘ π) k).variation, x (.inl ⟨0, by omega⟩) = 0) →
    let weight (χ : Fin m → Bool) :=
      ∏ i, c (r i) (referenceLatticeOrientedFlavor G (if χ i then 0 else 1)) /
        ((infraredScale G.shell 0 : ℂ) * Weak51.packet9InitialDensity G g (if χ i then 1 else -1))
    let N := (1 + nativeStepRatio G g 0)⁻¹ ^ (f / 2) *
      ((f.factorial : ℂ) * (packet7C3SeedPhysicalFactor G f : ℂ))
    HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
      let x i := y.val (s.symm (.inl i))
      let e (i : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (y.val (s.symm (.inr i))), r i)
      (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).toPrimitive.sourcePrepared 0
        (List.ofFn e) f a x *
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)))
      (N * ((f.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin f), (Equiv.Perm.sign π : ℂ) *
        ∑ χ, weight χ * ∫ᵛ x, (∏ i, o4WardSamplingPhase
          ((packet7InitialRadius G / 2)⁻¹ • (packet7C3Parameters G).chartInv (q (p π i)))
          (x (s i))) ∂[ContinuousLinearMap.mul ℝ ℂ; W π χ])) := by
  classical
  intro G α s p W hp weight N
  refine (routeBTaylorSeed_prepared_hasSum A b g c V hfin m f hm hm₂ r a hf ha
    hb hbπ q hsum hq hp).congr_fun ?_
  intro y
  let x i := y.val (s.symm (.inl i))
  let e (i : Fin m) : CoefficientRgEdge :=
    (selectedPatchFourierCoord (y.val (s.symm (.inr i))), r i)
  let M := (routeBTaylorSeed (packet8RouteBReferenceMixedRun A b g c V hfin)).toPrimitive
  let Z := (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).toPrimitive
  let phase := ∏ i, renormalizedLatticeCharacter
    (referencePlanar_legMomentum G.shell.p (a i).1) (x i)
  have hphase : phase ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.exp_ne_zero _)
  have hlen : (List.ofFn e).length = m := List.length_ofFn
  have hne : List.ofFn e ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil hne
  symm
  change M.sourcePrepared 0 (List.ofFn e) f a x * phase⁻¹ * _ =
    Z.sourcePrepared 0 (List.ofFn e) f a x * _
  rw [hds, M.sourcePrepared_zero_eq_endpoint rfl, Z.sourcePrepared_zero_eq_endpoint rfl]
  have hrow : M.initial (d, ds) f a x =
      Z.initial (d, ds) f a x * phase := by
    change ((d :: ds).length.factorial : ℂ)⁻¹ *
      ((1 + nativeStepRatio G g 0)⁻¹ ^ (f / 2) *
        routeBReferenceMixedSource G b g c
          (fun f m hf χ α => routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α))
          (d, ds) f a x) = _
    rw [routeBReferenceMixedSource_eq_phaseZero_mul]
    simp only [Z, packet8RouteBReferencePhaseZeroTaylorRun, routeBTaylorSeed,
      Item5PrescribedExpansion.toPrimitive, packet8RouteBReferencePhaseZeroRun,
      sourceRGRawNormalize, phase, G]
    ring
  change M.initial (d, ds) f a x * phase⁻¹ * _ = Z.initial (d, ds) f a x * _
  rw [hrow, mul_inv_cancel_right₀ hphase]

end TiltedIsing.Impl.RG.Packet3

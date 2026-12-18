-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrientedRun
public import TiltedIsing.Impl.RG.RouteBReferencePhaseZeroFourier
import TiltedIsing.Impl.RG.RouteBReferencePhaseZeroCarry
import TiltedIsing.Impl.RG.RouteBReferencePhaseZeroAliases

/-! # Fourier tests of the oriented initial source -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The conserving shell-zero test has one reversed amplitude in the
colour weight for each marked source, with the Taylor factors. -/
theorem routeBOrientedTaylorRun_prepared_hasSum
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
      ∏ i, (-c (r i) (referenceLatticeOrientedFlavor G (if χ i then 0 else 1))) /
        ((infraredScale G.shell 0 : ℂ) * Weak51.packet9InitialDensity G g (if χ i then 1 else -1))
    let N := (1 + nativeStepRatio G g 0)⁻¹ ^ (f / 2) *
      ((f.factorial : ℂ) * (packet7C3SeedPhysicalFactor G f : ℂ))
    HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
      let x i := y.val (s.symm (.inl i))
      let e (i : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (y.val (s.symm (.inr i))), r i)
      (routeBOrientedTaylorRun A b g c V hfin).toPrimitive.sourcePrepared 0
        (List.ofFn e) f a x *
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)))
      (N * ((f.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin f), (Equiv.Perm.sign π : ℂ) *
        ∑ χ, weight χ * ∫ᵛ x, (∏ i, o4WardSamplingPhase
          ((packet7InitialRadius G / 2)⁻¹ • (packet7C3Parameters G).chartInv (q (p π i)))
          (x (s i))) ∂[ContinuousLinearMap.mul ℝ ℂ; W π χ])) := by
  intro G α s p W hp weight N
  rw [routeBOrientedTaylorRun_prepared_zero]
  exact packet8RouteBReferencePhaseZeroTaylorRun_prepared_hasSum A b g (-c) V hfin
    m f hm hm₂ r a hf ha hb hbπ q hsum hq hp

/-- On a nonzero reciprocal sector the oriented shell-zero test vanishes
at each of the two retained source orders. -/
theorem routeBOrientedTaylorRun_prepared_hasSum_zero_of_reciprocal
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (m f : ℕ) (hm : 1 ≤ m) (hm₂ : m ≤ 2) (r : Fin m → Fin 3)
    (a : Fin f → JetLeg)
    (hf : 2 ≤ f ∧ Even f ∧ InfraredBalancedLabels (fun i => (a i).1))
    (ha : ∀ i, (a i).2 = JetMultiIndex.zero)
    (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (q : Fin (f+m-1+1) → ℝ × ℝ) (hrec : InfraredReciprocalMomentum (∑ i, q i)) (hne : (∑ i, q i) ≠ 0)
    (hq : ∀ i, ‖q i‖ ≤ routeBReferenceSlotRadius (physicalNativeShellChart A) f m hf.1 b i) :
    let G := physicalNativeShellChart A
    let α := packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a i).1)
    let s := nativeUVC3LatticeSlots f m hf.1
    (∀ (π : Equiv.Perm (Fin f)) χ k, ∀ᵐ x ∂(V f m hf.1 χ (α ∘ π) k).variation, x (.inl ⟨0, by omega⟩) = 0) →
    HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
      let x i := y.val (s.symm (.inl i))
      let e (i : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (y.val (s.symm (.inr i))), r i)
      (routeBOrientedTaylorRun A b g c V hfin).toPrimitive.sourcePrepared 0
        (List.ofFn e) f a x *
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)))
      0 := by
  intro G α s hp
  rw [routeBOrientedTaylorRun_prepared_zero]
  exact packet8RouteBReferencePhaseZeroTaylorRun_prepared_hasSum_zero_of_reciprocal
    A b g (-c) V hfin m f hm hm₂ r a hf ha hb hbπ q hrec hne hq hp

/-- The direct singleton carry on the zero-transfer probe reads the
signed mass in the oriented source units. -/
theorem routeBOrientedTaylorRun_sourceCarry_zeroTransfer
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hb : 0 < b) (hbπ : 2 * b < Real.pi) (e : CoefficientRgEdge) (i : Fin 2)
    (hp : ∀ (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) k,
      ∀ᵐ x ∂(V 2 1 (by decide) χ α k).variation, x (.inl 0) = 0) :
    let G := physicalNativeShellChart A
    let a : Fin 2 → JetLeg := fun l => (![jetBlackLabel i, jetWhiteLabel i] l, JetMultiIndex.zero)
    let α := packet7C3SeedLabelEquiv G 2 (fun l => referenceTorus_jetToLabel (a l).1)
    let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
    let weight (χ : Fin 1 → Bool) :=
      ∏ l, (-c e.2 (referenceLatticeOrientedFlavor G (if χ l then 0 else 1))) /
        ((infraredScale G.shell 0 : ℂ) * Weak51.packet9InitialDensity G g (if χ l then 1 else -1))
    (routeBOrientedTaylorRun A b g c V hfin).toPrimitive.sourceCarry 0 e i i =
      ((1 + nativeStepRatio G g 0)⁻¹ * (packet7C3SeedPhysicalFactor G 2 : ℂ)) *
        (∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
          ∑ χ, weight χ * W 2 1 (by decide) χ (α ∘ π) Set.univ) := by
  intro G a α W weight
  have hCarry : (routeBOrientedTaylorRun A b g c V hfin).toPrimitive.sourceCarry 0 e i i =
      (packet8RouteBReferencePhaseZeroTaylorRun A b g (-c) V hfin).toPrimitive.sourceCarry 0 e i i := by
    simp only [Item5PrimitivePrefix.sourceCarry, ite_eq_left rfl]
    rfl
  rw [hCarry]
  exact routeBPhaseZeroTaylorRun_sourceCarry_zeroTransfer A b g (-c) V hfin hb hbπ e i hp

end TiltedIsing.Impl.RG.Packet3

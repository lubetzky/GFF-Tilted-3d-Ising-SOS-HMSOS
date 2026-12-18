-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceTaylorSeed
public import TiltedIsing.Impl.RG.RouteBReferencePreparedFourier
public import TiltedIsing.Impl.RG.RouteBReferenceDiagonalProbe
public import TiltedIsing.Impl.RG.F54ReferenceRun
import TiltedIsing.Impl.RG.RouteBReferenceReceivingSymbol
import Mathlib.Tactic

/-! # Prepared input and output of the Taylor-normalized Route B run -/

public section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The corrected shell-zero row has the Taylor source units on the
same conserving tests, with the original field factorial. -/
theorem routeBTaylorSeed_prepared_hasSum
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
      (routeBTaylorSeed (packet8RouteBReferenceMixedRun A b g c V hfin)).toPrimitive.sourcePrepared 0
        (List.ofFn e) f a x *
        (∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum G.shell.p (a i).1) (x i))⁻¹ *
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)))
      (N * ((f.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin f), (Equiv.Perm.sign π : ℂ) *
        ∑ χ, weight χ * ∫ᵛ x, (∏ i, o4WardSamplingPhase
          ((packet7InitialRadius G / 2)⁻¹ • (packet7C3Parameters G).chartInv (q (p π i)))
          (x (s i))) ∂[ContinuousLinearMap.mul ℝ ℂ; W π χ])) := by
  classical
  intro G α s p W hp weight N
  let X := packet8RouteBReferenceMixedRun A b g c V hfin
  have hm₀ : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h := (packet8RouteBReferenceMixedRun_prepared_hasSum
    A b g c V hfin m f hm hm₂ r a hf ha hb hbπ q hsum hq hp).mul_left
      (m.factorial : ℂ)⁻¹
  convert h using 1
  · funext y
    let e (i : Fin m) : CoefficientRgEdge :=
      (selectedPatchFourierCoord (y.val (s.symm (.inr i))), r i)
    have hlen : (List.ofFn e).length = m := List.length_ofFn
    have hne : List.ofFn e ≠ [] := by
      intro he
      rw [he] at hlen
      simp at hlen
      omega
    obtain ⟨d, ds, he⟩ := List.exists_cons_of_ne_nil hne
    have hlength : (d :: ds).length = m := he ▸ hlen
    have hrow := routeBTaylorSeed_sourcePrepared_zero X rfl (d, ds) f a
      (fun i => y.val (s.symm (.inl i)))
    change (((d :: ds).length.factorial : ℂ) * _) = _ at hrow
    rw [hlength, ← he] at hrow
    dsimp only
    rw [← mul_assoc, ← mul_assoc, ← hrow, ← mul_assoc, inv_mul_cancel₀ hm₀, one_mul]
  · have hN : N = (m.factorial : ℂ)⁻¹ *
        ((1 + nativeStepRatio G g 0)⁻¹ ^ (f / 2) *
          ((f.factorial : ℂ) * (m.factorial : ℂ) * (packet7C3SeedPhysicalFactor G f : ℂ))) := by
      dsimp only [N]
      field_simp
    calc
      N * _ = ((m.factorial : ℂ)⁻¹ *
          ((1 + nativeStepRatio G g 0)⁻¹ ^ (f / 2) *
            ((f.factorial : ℂ) * (m.factorial : ℂ) * (packet7C3SeedPhysicalFactor G f : ℂ)))) * _ :=
        congrArg (fun z : ℂ => z * _) hN
      _ = _ := mul_assoc _ _ _

/-- The corrected run uses the same native diagonal restore on the singleton sector. -/
theorem routeBTaylorSeed_singleton_local_of_finiteDensity_and_diagonalRead
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ n, V f m hf χ α n = 0)
    (hratio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2) :
    let D := physicalNativeShellChart A
    let X := routeBTaylorSeed (packet8RouteBReferenceMixedRun A b g c V hfin)
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    packet7C3OutgoingDensity D g 0 w ≠ 0 →
    Tendsto (fun L : ℝ => nativeFiniteDensity D g w L (k+1)) atTop
      (𝓝 (packet7C3ComplexDensity D g (k+1) w)) →
    (i = j → X.toPrimitive.bilinearRead k e i j =
      c e.2 i * (nativeDivisor D g (k+1) * packet7C3Density D g (k+1) w)) →
    X.source (k+1) e i j = (1 + (X.history (k+1)).2)⁻¹ * X.toPrimitive.bilinearRead k e i j := by
  intro D X w hcal hDensity hRead
  change _ = (1 + (X.history (k+1)).2)⁻¹ *
    (routeBTaylorSeed (packet8RouteBReferenceMixedRun A b g c V hfin)).toPrimitive.bilinearRead k e i j
  rw [routeBTaylorSeed_bilinearRead]
  exact packet8RouteBReferenceMixedRun_singleton_local_of_finiteDensity_and_diagonalRead
    A b g c V hfin hV hratio k e i j hcal hDensity
    (fun hij => (routeBTaylorSeed_bilinearRead _ _ _ _ _).symm.trans (hRead hij))

/-- The prepared labelled pair at a positive shell uses the signed
field recursion on the polarized children and one incoming field conversion. -/
theorem Item5PrimitivePrefix.routeB_pair_prepared_succ_polarize {D : KernelChart}
    (X : Item5PrimitivePrefix D) (j : ℕ) (e f : CoefficientRgEdge)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let w : SourceWord := [e, f]
    let B (u : SourceWord) : Raw := fun k l y => (u.length.factorial : ℂ) *
      X.sourcePrepared j u k l y
    2 * X.sourcePrepared (j+1) w n a x =
      (1 + (X.history (j+1)).2)⁻¹ ^ (n / 2) *
        (B w n a x + (∑' d : JetKernelOneStepCanonicalSelfIndex,
          sourceRGRawColorContraction (X.paired j) 1 d.datum (fun _ => B w) n a x) +
        ∑' k : ℕ, ∑' d : JetKernelOneStepColorDatum (k+2), ((k+2).factorial : ℂ)⁻¹ *
          ∑ owner : Fin w.length → Fin (k+2),
            sourceRGRawColorContraction (X.paired j) (k+2) d
              (fun i => B (subword w owner i)) n a x) := by
  classical
  intro w B
  have h := routeB_orderedField_polarize (X.paired j) (X.sourcePrepared j) w n a x
  dsimp only at h
  have htwo : (w.length.factorial : ℂ) = 2 := rfl
  conv_lhs at h => rw [htwo]
  rw [← h, X.routeB_pair_prepared_succ j e f]
  simp only [sourceRGRawNormalize, mul_left_comm, w]

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The final pair kernel restores the source factorial exactly once.
Its ordered vertices retain their own factorials. -/
theorem p180Item5Kernel_eq_polarized_contractions {D : KernelChart}
    (v : ℂ) (X : Item5PrescribedExpansion D) (j : ℕ) (i t : Fin 3) (z : ℤ × ℤ) :
    let e := List.ofFn (![(0, i), (-z, t)] : Fin 2 → CoefficientRgEdge)
    let U := X.toPrimitive.sourcePrepared j
    let B (w : SourceWord) : Raw := fun n a x => (w.length.factorial : ℂ) * U w n a x
    p180Item5Kernel v X j i t z = v *
      (∑' k : ℕ, ∑' d : SourceRGVacuumColorDatum (k+1), ((k+1).factorial : ℂ)⁻¹ *
        ∑ f : Fin e.length → Fin (k+1),
          sourceRGVacuumContraction (X.toPrimitive.paired j) (k+1) d
            (fun l => B (subword e f l))) := by
  classical
  intro e U B
  have he : e.length = 2 := List.length_ofFn
  have hne : e ≠ [] := by
    intro h
    simp [h] at he
  have h := routeB_connectedScalar_polarize (X.toPrimitive.paired j) U e hne
  dsimp only at h
  have htwo : (e.length.factorial : ℂ) = 2 := by rw [he]; norm_num [Nat.factorial]
  rw [htwo] at h
  rw [← h]
  change 2 * (v * connectedScalar (X.toPrimitive.paired j) U e) =
    v * (2 * connectedScalar (X.toPrimitive.paired j) U e)
  exact mul_left_comm _ _ _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

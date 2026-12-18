-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeSeries
public import TiltedIsing.Impl.RG.RouteBReferenceDiagonalZeroFibre
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedRestore
public import TiltedIsing.Impl.RG.DensityUnitTrim

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionBilinear
import all TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroCentered

/-! # Unary contractions of the propagated density unit -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The zeroth ordinary order at positive lag consists of the signed
self-contraction of the actual trimmed input. The incoming uncontracted
probe vanishes under the last trim. -/
theorem packet8Density_nativeUnit_zeroOrder_eq_self_of_positiveLag
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    {j t : ℕ} (ht : t < j) (hd : nativeDivisor D g j ≠ 0) :
    let X := nativeBirthIterate D g w L j t
    let C := nativeReceivingCovariance D g L j
    let read := nativeOutgoingProbe D g w L (j+1)
    read (partialWick C (substitute (rescaleEven (nativeDivisor D g j)⁻¹ X))) =
      read (nativeSelfContraction D g L j X) := by
  intro X C read
  have hCentered : nativeOutgoingProbe D g w L j X = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    change nativeOutgoingProbe D g w L (k+1)
      (sourceRemainderEvolution (nativeReceivingRemainder D g w L) (t+1) (k+1)
        (nativeReceivingRemainder D g w L t (nativeSourceUnit D g w L t))) = 0
    by_cases hk : t+1 ≤ k
    · rw [sourceRemainderEvolution, ite_eq_left hk, LinearMap.comp_apply]
      exact nativeOutgoingProbe_receivingRemainder D g w hL hn k hd _
    · have htk : t = k := by omega
      subst t
      rw [sourceRemainderEvolution_self, LinearMap.id_apply]
      exact nativeOutgoingProbe_receivingRemainder D g w hL hn k hd _
  simpa only [hCentered, mul_zero, zero_add] using
    routeB_nativeOutgoingDiagonal_zero_eq_carry_add_self D g w L j X

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow.TwoRun

/-- Restoring the ordinary seed leaves the native outgoing field divisor
in the sampled unit readout, at the successor of the receiving shell. -/
theorem packet8Density_restoredUnit_outgoingDivisor_eq_native
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) :
    let B := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    1 + B.outgoing j = nativeDivisor (physicalNativeShellChart A) g (j+1) := rfl

/-- The zero-jet coefficient at positive lag is removed by the sampled
trim. The zeroth ordinary order is therefore the unary colour sum. -/
theorem Item5PrimitivePrefix.unit_diagonalOrdinaryOrder_zero_eq_self_of_positiveLag
    {D : KernelChart} (B : Item5PrimitivePrefix D) {j t : ℕ} (ht : t < j)
    (e : CoefficientRgEdge) (i : Fin 2) :
    let X := B.withUnitSource t e i i
    let a : Fin 2 → JetLeg := fun l =>
      ((![jetBlackLabel i, jetWhiteLabel i] : Fin 2 → Fin 4) l, JetMultiIndex.zero)
    (Summable fun u : (Fin 2 → Pt) × OrderedFieldRoot =>
      ‖orderedFieldRoot (X.paired j) (X.sourcePrepared j) [e] u.2 2 a
        (fun l => u.1 l + anchor e)‖) →
    X.diagonalOrdinaryOrder j e i 0 =
      ∑' u : (Fin 2 → Pt) × JetKernelOneStepCanonicalSelfIndex,
        sourceRGRawColorContraction (X.paired j) 1 u.2.datum (fun _ => X.sourcePrepared j [e])
          2 a (fun l => u.1 l + anchor e) := by
  intro X a hMass
  have hZero (x : Fin 2 → Pt) : X.sourcePrepared j [e] 2 a x = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hSource : X.source (k+1) e = 0 := by
      funext u v
      simp [X, withUnitSource, show k+1 ≠ t by omega]
    change X.sourcePrepared (k+1) [e] 2
      (fun l => ((![jetBlackLabel i, jetWhiteLabel i] : Fin 2 → Fin 4) l, JetMultiIndex.zero)) x = 0
    rw [X.sourcePrepared_succ_zero_bilinear, hSource, sourceLocal_zero] <;> rfl
  have hOrder : X.diagonalOrdinaryOrder j e i 0 =
      (∑' x : Fin 2 → Pt, X.sourcePrepared j [e] 2 a (fun l => x l + anchor e)) +
      ∑' u : (Fin 2 → Pt) × JetKernelOneStepCanonicalSelfIndex,
        sourceRGRawColorContraction (X.paired j) 1 u.2.datum (fun _ => X.sourcePrepared j [e])
          2 a (fun l => u.1 l + anchor e) :=
    X.diagonalOrdinaryOrder_zero_eq_carry_add_self_of_summable j e i hMass
  simpa only [hZero, tsum_zero, zero_add] using hOrder

end TiltedIsing.Impl.RG.Packet3


-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeOrdinaryContacts
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingPlaneFourier
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import Mathlib.Tactic.LinearCombination

/-! # Subtracting the common ordinary contraction at the receiving shell -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The ordinary receiving divisor commutes with exterior alternation, and
the signed kinetic table adds its own exterior read. -/
theorem packet9RouteB_preparedOrdinaryAction_eq_add_kinetic
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (V : SelectedPlaneWords)
    {f : ℕ} (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) :
    receiverAction D (prepared D g j V) Fin.elim0 α μ =
      (1 + nativeStepRatio D g j)⁻¹ ^ (f/2) * receiverAction D V Fin.elim0 α μ +
        receiverAction D (selectedP180KineticSubtraction D g j) Fin.elim0 α μ := by
  classical
  have hLeaf (β : ReceiverLegs f) (q : Slots f 0 → Plane) :=
    @packet9RouteBReference_preparedPlaneLeaf_eq D g j V f 0 β Fin.elim0 q
      (complexMeasure_isFiniteMeasure_variation _)
  unfold receiverAction receiverAlt
  simp only [hLeaf, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  refine Finset.sum_congr rfl fun β _ => ?_
  ring

/-- On the restored prefix, the conserved ordinary contact difference
is the signed kinetic read once the common untrimmed read and the
derivative track's full receiving read are identified. -/
theorem packet9RouteB_ordinaryContactDifference_of_receivingRead
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) (hfin) (j n : ℕ)
    (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ) (V : SelectedPlaneWords)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := physicalNativeShellChart A
    let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
    let ν (f : ℕ) (a : Fin f → Bool × Bool) :=
      if hf : 2 ≤ f then
        (packet7C3SeedPhysicalFactor D f : ℂ) •
          routeBReferenceUVMeasure D g F f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
      else 0
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let B := (jetKernelCanonicalIntegration (fun _ => Q.paired j)).integration j
      ((physicalKernelChart A false).input (j := j) (fun i => Q.history i.val) (Q.ordinaryPrefix j))
    let K := (sourceRGIntegration D (criticalComplexShells D (nativeStepRatio D g) true)).integration j
      (bulk D (fun _ => ν) g j)
    let S := infraredScale D.shell (j+1)
    let ℓ := (Q.history (j+1)).1
    let L := JetKernel.localize D.shell.p S (B.localReadout S)
    let N := JetKernel.localize D.shell.p S ⟨ℓ.1,ℓ.2.1,0⟩
    let C := JetKernel.localize D.shell.p S ⟨0,0,ℓ.2.2⟩
    let w := ((1 + (Q.history (j+1)).2)⁻¹) ^ ((n+2)/2)
    let μ := planeRetainedMomenta α u
    let γ := planeColourOfLabel D ∘ α
    let p := (packet7C3SeedPhysicalFactor D (n+2) : ℂ)
    (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
    (K.normalize (nativeDivisor D g (j+1))).FiniteAt κ ρ S →
    ((K.normalize (nativeDivisor D g (j+1))).trim D.shell (j+1)).FiniteAt κ ρ S →
    (∀ l, momentumNorm (D.A (u l)) < 2 * S) →
    (∑ l, infraredPhysicalMomenta D.shell.p α u l) = 0 →
    B.symbol (n+1) α u = p * receiverAction D V Fin.elim0 γ μ →
    (bulk D (fun _ => ν) g (j+1)).symbol (n+1) α u =
      p * receiverAction D (prepared D g (j+1) V) Fin.elim0 γ μ →
    w * (N.symbol (n+1) α u - L.symbol (n+1) α u) + C.symbol (n+1) α u =
      p * receiverAction D (selectedP180KineticSubtraction D g (j+1)) Fin.elim0 γ μ := by
  intro D Z Q ν B K S ℓ L N C w μ γ p hguard hK hTrim hBand hCons hRaw hPrepared
  let : JetSamplingKernel := jetF54SamplingKernel D
  have hBK : B = K := by
    apply JetKernel.ext_value
    exact (Q.orderedField_nil_eq_ordinaryIntegration j).symm.trans
      (packet9RouteB_allOrderOrdinary_eq_bulk_of_ratio A band g c F hfin hguard j).2
  have hu : SourceRGPhysicalMomenta D (j+1) α u := by
    refine ⟨fun i => (hBand i).le, ?_⟩
    rw [hCons]
    exact ⟨0,0,by ext <;> simp⟩
  have hRead := packet9RouteB_bulk_ordinaryReceivingSymbol_of_finiteAt D g (fun _ => ν)
    j n α u hκ hρ hK hTrim hu
  have hN : N = 0 := by
    change JetKernel.localize D.shell.p S ⟨0,0,0⟩ = 0
    apply JetKernel.ext_value
    funext f a x
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic,
      jetLocalQuartic, JetKernel.onsite]
    rfl
  have hC : C = jetLocalQuartic D.shell.p (packet7C3ComplexQuartic D (j+1) g) := by
    change JetKernel.localize D.shell.p S ⟨0,0,packet7C3Quartic D g (j+1)⟩ = _
    rw [packet7C3ComplexQuartic_real]
    apply JetKernel.ext_value
    funext f a x
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]
  have hW : w = (1 + nativeStepRatio D g (j+1))⁻¹ ^ ((n+2)/2) := rfl
  change (bulk D (fun _ => ν) g (j+1)).symbol (n+1) α u =
    w * (K.symbol (n+1) α u - (JetKernel.localize D.shell.p S (K.localReadout S)).symbol (n+1) α u) +
      (jetLocalQuartic D.shell.p (packet7C3ComplexQuartic D (j+1) g)).symbol (n+1) α u at hRead
  rw [← hC, ← hBK] at hRead
  change (bulk D (fun _ => ν) g (j+1)).symbol (n+1) α u =
    w * (B.symbol (n+1) α u - L.symbol (n+1) α u) + C.symbol (n+1) α u at hRead
  rw [hRaw, hPrepared, packet9RouteB_preparedOrdinaryAction_eq_add_kinetic, ← hW] at hRead
  rw [hN]
  have hZero : (0 : JetKernel D.shell.p).symbol (n+1) α u = 0 := by
    have hv (f : ℕ) (a : Fin f → JetLeg) (x : Fin f → Pt) :
        (0 : JetKernel D.shell.p).value f a x = 0 := rfl
    simp [JetKernel.symbol, hv]
  rw [hZero]
  linear_combination -hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

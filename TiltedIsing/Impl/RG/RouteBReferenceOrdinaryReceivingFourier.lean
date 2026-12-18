-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryReceivingSplit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceClasses
import all TiltedIsing.Impl.RG.RouteBReferenceSeedOrdinary
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickExactSupport
import Mathlib.Tactic

/-! # Fourier readout of the ordinary receiving contacts -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

private theorem ordinaryReceiving_hasSum_add
    {p : Fin 2 → ℝ × ℝ} [JetSamplingKernel]
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ)
    (T N C : JetKernel p) (hT : T.FiniteAt κ ρ s) (hN : N.FiniteAt κ ρ s)
    (hC : C.FiniteAt κ ρ s) (w : ℂ) (F : Raw)
    (hF : ∀ a x, F (n+2) a x = w * (T.value (n+2) a x + N.value (n+2) a x) + C.value (n+2) a x) :
    HasSum (fun y : (Fin (n+2) → JetMultiIndex) × RGAnchoredPositionTuple (n+1) =>
      F (n+2) (fun i => (α i,y.1 i)) y.2.val *
        (jetSymbolPhase α u y.2.val * jetWordMultiplier α y.1 u))
      (w * (T.symbol (n+1) α u + N.symbol (n+1) α u) + C.symbol (n+1) α u) := by
  refine ((((finiteSymbolHasSum hT hκ hρ hs n α u).add
    (finiteSymbolHasSum hN hκ hρ hs n α u)).mul_left w).add
      (finiteSymbolHasSum hC hκ hρ hs n α u)).congr_fun fun y => ?_
  rw [hF]
  simp only [Pi.add_apply, add_mul, mul_add, mul_assoc]

private theorem ordinaryReceiving_hasSum_at_chart
    (D : AdaptedInfraredCutoffData) (j n : ℕ)
    (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ)
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (B : JetKernel D.shell.p) (c : JetFlowLocalVector) (w z : ℂ) (F : Raw) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let T := B.trim D.shell (j+1)
    let S := infraredScale D.shell (j+1)
    let L := JetKernel.localize D.shell.p S (B.localReadout S)
    let N := JetKernel.localize D.shell.p S ⟨c.1,c.2.1,0⟩
    let C := JetKernel.localize D.shell.p S ⟨0,0,c.2.2⟩
    B.FiniteAt κ ρ s → T.FiniteAt κ ρ s → SourceRGPhysicalMomenta D (j+1) α u →
    (∀ a x, F (n+2) a x = w * (T.value (n+2) a x + N.value (n+2) a x) +
      (jetLocalQuartic D.shell.p c.2.2).value (n+2) a x) →
    B.symbol (n+1) α u = z →
    HasSum (fun y : (Fin (n+2) → JetMultiIndex) × RGAnchoredPositionTuple (n+1) =>
      F (n+2) (fun i => (α i,y.1 i)) y.2.val *
        (jetSymbolPhase α u y.2.val * jetWordMultiplier α y.1 u))
      (w * (z - L.symbol (n+1) α u + N.symbol (n+1) α u) + C.symbol (n+1) α u) := by
  intro T S L N C hB hT hu hF hz
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have ht : T.symbol (n+1) α u = z - L.symbol (n+1) α u :=
    (criticalF54_trim_symbol_eq_sub_adapted D (j+1) hB hκ hρ hs hT n α u hu).trans
      (congrArg (· - L.symbol (n+1) α u) hz)
  have hFin (l : JetLocalCoefficients) : (JetKernel.localize D.shell.p S l).FiniteAt κ ρ s :=
    (JetKernel.localize_isOnsite D.shell.p S l).finiteAt_of_degree_bound 4
      (JetKernel.localize_value_eq_zero_of_four_lt D.shell.p S l) κ ρ s
  have hN : N.FiniteAt κ ρ s := hFin ⟨c.1,c.2.1,0⟩
  have hC : C.FiniteAt κ ρ s := hFin ⟨0,0,c.2.2⟩
  have hCval a x : C.value (n+2) a x = (jetLocalQuartic D.shell.p c.2.2).value (n+2) a x := by
    simp [C, JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]
  have hSum := ordinaryReceiving_hasSum_add hκ.le hρ hs n α u T N C hT hN hC w F
    (fun a x => (hF a x).trans (congrArg (fun v => w * (T.value (n+2) a x + N.value (n+2) a x) + v)
      (hCval a x).symm))
  rw [ht] at hSum
  exact hSum

/-- The ordinary successor has the untrimmed Fourier sum less its Taylor readout plus the
prescribed ordinary contacts. The symbol comparison is on the actual adapted carrier and
applies to reciprocal transfer as well as to zero transfer. -/
theorem packet9RouteB_ordinaryReceiving_hasSum_of_untrimmed
    (A : AdaptedInfraredCutoffData) (Q : Item5PrimitivePrefix (physicalKernelChart A false))
    (j n : ℕ) (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ)
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) (z : ℂ) :
    let D := physicalNativeShellChart A
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let B : JetKernel D.shell.p := (jetKernelCanonicalIntegration (fun _ => Q.paired j)).integration j
      ((physicalKernelChart A false).input (j := j) (fun i => Q.history i.val) (Q.ordinaryPrefix j))
    let T := B.trim D.shell (j+1)
    let c := (Q.history (j+1)).1
    let S := infraredScale D.shell (j+1)
    let L := JetKernel.localize D.shell.p S (B.localReadout S)
    let N := JetKernel.localize D.shell.p S ⟨c.1,c.2.1,0⟩
    let C := JetKernel.localize D.shell.p S ⟨0,0,c.2.2⟩
    let I := (Fin (n+2) → JetMultiIndex) × RGAnchoredPositionTuple (n+1)
    let test (y : I) := jetSymbolPhase α u y.2.val * jetWordMultiplier α y.1 u
    let label (y : I) (i : Fin (n+2)) := (α i,y.1 i)
    B.FiniteAt κ ρ s → T.FiniteAt κ ρ s →
    SourceRGPhysicalMomenta D (j+1) α u →
    HasSum (fun y : I => orderedField (Q.paired j) (Q.sourcePrepared j) []
      (n+2) (label y) y.2.val * test y) z →
    HasSum (fun y : I => Q.sourcePrepared (j+1) [] (n+2) (label y) y.2.val * test y)
      (((1 + (Q.history (j+1)).2)⁻¹) ^ ((n+2)/2) *
        (z - L.symbol (n+1) α u + N.symbol (n+1) α u) + C.symbol (n+1) α u) := by
  intro D B T c S L N C I test label hB hT hu hUntrimmed
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hBV : B.value = orderedField (Q.paired j) (Q.sourcePrepared j) [] :=
    (Q.orderedField_nil_eq_ordinaryIntegration j).symm
  have hz : B.symbol (n+1) α u = z := by
    exact ((finiteSymbolHasSum hB hκ.le hρ hs n α u).congr_fun fun y =>
      congrArg (fun K => K (n+2) (label y) y.2.val * test y) hBV.symm).unique hUntrimmed
  exact ordinaryReceiving_hasSum_at_chart D j n α u hκ hρ hs B c _ z
    (Q.sourcePrepared (j+1) []) hB hT hu (Q.routeB_sourcePrepared_succ_nil_split j (n+2)) hz

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

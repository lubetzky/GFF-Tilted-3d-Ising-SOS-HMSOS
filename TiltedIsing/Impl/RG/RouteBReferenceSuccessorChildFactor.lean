-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSignedFibreComparison
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder

/-! # Singleton child factors in a positive-shell sourced contraction -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The singleton child differs from its normalized untrimmed carry by the
signed correction and the prescribed contact. This is the factor
evaluated at the child placement before a binary allocation is summed. -/
theorem packet9RouteB_preparedSingleton_sub_untrimmedCarry
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : CoefficientRgEdge)
    (f : ℕ) (a : Fin f → JetLeg) (x : Fin f → Pt) :
    let K := orderedField (X.paired j) (X.sourcePrepared j) [e]
    let ζ := 1 + (X.history (j+1)).2
    let B := bilinear e K
    let T := sourceBilinearAlternating (fun l =>
      @sourceBilinearSpatialRemainder D.sampler D.shell (j+1) (B l))
    X.sourcePrepared (j+1) [e] f a x - sourceRGRawNormalize ζ K f a x =
      sourceRGRawNormalize ζ (sourceRGRawSub (liftBilinear e T) (liftBilinear e B)) f a x +
        sourceLocal e (X.source (j+1) e) f a x := by
  intro K ζ B T
  have hj : j+1 ≠ 0 := by omega
  simp only [Item5PrimitivePrefix.sourcePrepared, Item5PrimitivePrefix.sourcePrefix,
    KernelChart.sourceInput, ne_eq, not_false_eq_true, and_self,
    eq_self, ite_true, hj,
    Item5PrimitivePrefix.state, KernelChart.z, Fin.val_last]
  change sourceRGRawNormalize ζ (D.sourceR (j+1) e K) f a x +
      sourceLocal e (X.source (j+1) e) f a x - sourceRGRawNormalize ζ K f a x = _
  simp only [KernelChart.sourceR, sourceRGRawNormalize, sourceRGRawAdd,
    sourceRGRawSub, B, T]
  ring

private theorem spatialRemainder_zeroJet [JetSamplingKernel] (D : InfraredShellData)
    (k : ℕ) (K : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ) (x : Fin 2 → Pt) :
    sourceBilinearSpatialRemainder D k K (fun _ => JetMultiIndex.zero) x = 0 := by
  unfold sourceBilinearSpatialRemainder
  rw [← tsum_zero]
  apply tsum_congr
  intro i
  have hi := i.property
  change remainderOutput i.val = (zeroWord, x) at hi
  obtain ⟨v, hv⟩ := i
  cases v with
  | inl u =>
    have hu : u.1 = zeroWord := congrArg Prod.fst hv
    simp [remainderCoefficient, carried, hu]
  | inr u =>
    have hu : sourceBilinearUnit u.2.1 u.2.2.1 = zeroWord := congrArg Prod.fst hv
    have h := congrArg (fun f => (f u.2.1).val u.2.2.1) hu
    simp [sourceBilinearUnit, zeroWord, JetMultiIndex.unit, JetMultiIndex.zero] at h

/-- The degree-two zero-jet factor of a placed singleton is entirely the
prescribed contact. In particular, it vanishes off the source site. -/
theorem packet9RouteB_preparedSingleton_zeroJet_eq_contact
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : CoefficientRgEdge)
    (a : Fin 2 → Fin 4) (x : Fin 2 → Pt) :
    X.sourcePrepared (j+1) [e] 2 (fun i => (a i, JetMultiIndex.zero)) x =
      sourceLocal e (X.source (j+1) e) 2 (fun i => (a i, JetMultiIndex.zero)) x := by
  let K := orderedField (X.paired j) (X.sourcePrepared j) [e]
  have h := packet9RouteB_preparedSingleton_sub_untrimmedCarry
    X j e 2 (fun i => (a i, JetMultiIndex.zero)) x
  change _ - sourceRGRawNormalize _ K 2 _ x = _ at h
  simp only [sourceRGRawNormalize, sourceRGRawSub, liftBilinear, sourceRGRawSector,
    dite_true, bilinear, sub_add_cancel] at h
  have hR (p : Fin 2 → Pt) (b : Fin 2 → Fin 4) :
      sourceBilinearAlternating (fun l =>
        @sourceBilinearSpatialRemainder D.sampler D.shell (j+1) (bilinear e K l))
        b (fun _ => JetMultiIndex.zero) p = 0 := by
    simp [sourceBilinearAlternating, jetKernelOneStepAlternating, Function.comp_def,
      spatialRemainder_zeroJet]
  rw [hR, zero_sub, mul_neg, neg_add_eq_sub] at h
  exact sub_left_injective h

/-- A split-source binary history with a degree-two zero-jet singleton
child vanishes when either of that child's fields leaves its anchor. -/
theorem packet9RouteB_preparedSingleton_zeroJet_eq_zero_offSite
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : CoefficientRgEdge)
    (a : Fin 2 → Fin 4) (x : Fin 2 → Pt) (hx : x ≠ fun _ => anchor e) :
    X.sourcePrepared (j+1) [e] 2 (fun i => (a i, JetMultiIndex.zero)) x = 0 := by
  rw [packet9RouteB_preparedSingleton_zeroJet_eq_contact]
  exact item5_sourceLocal_eq_zero_of_unsupported e _ _ x (fun h => hx h.2)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

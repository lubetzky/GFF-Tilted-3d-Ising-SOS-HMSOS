-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOutgoingTests
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickTaylor
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation

/-! # Native field Taylor allocation in the original signed Wick term -/

public section

namespace TiltedIsing.Impl.RG

open Classical Packet3 Weak51 Weak51.FiniteWindow.TwoRun

private theorem sourceDirectionalDerivative_add_const_of_nonempty
    {E : Finset CoefficientRgEdge} (vs : List (CoefficientRgFiniteSource E)) (hvs : vs ≠ [])
    (c : ℂ) (f : CoefficientRgFiniteSource E → ℂ) (hf : AnalyticAt ℂ f 0) :
    sourceDirectionalDerivative vs (fun A => c + f A) 0 =
      sourceDirectionalDerivative vs f 0 := by
  have hd : vs.length ≠ 0 := (List.length_pos_iff.mpr hvs).ne'
  have hc : AnalyticAt ℂ (fun _ : CoefficientRgFiniteSource E => c) 0 := analyticAt_const
  change sourceDirectionalDerivative vs ((fun _ : CoefficientRgFiniteSource E => c) + f) 0 = _
  rw [← List.ofFn_get vs, sourceDirectionalDerivative_ofFn (hc.add hf), sourceDirectionalDerivative_ofFn hf]
  change iteratedFDeriv ℂ vs.length ((fun _ => c) + f) 0 vs.get = _
  rw [iteratedFDeriv_add_apply hc.contDiffAt hf.contDiffAt]
  simp only [iteratedFDeriv_const_of_ne hd c, Pi.zero_apply, zero_add]

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- At each signed field Wick datum of the physical native run, the native
Taylor read is Item 5's ordered allocation with the actual signed children. -/
theorem p8YFieldWickTerm_taylorReadout_eq_allocate (j : ℕ) (l : SourceWord)
    {E : Finset CoefficientRgEdge} (hl : ∀ u ∈ l, u ∈ E)
    (ha : ∀ n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField j A n α x) 0)
    {r : ℕ} (c : JetKernelOneStepColorDatum (r+1))
    (α : Fin c.external → JetLeg) (x : Fin c.external → Pt)
    (u : SourceRGOutgoingWickIndex c) :
    let e (t : Fin l.length) : E := ⟨l.get t, hl _ (List.get_mem l t)⟩
    let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      (T.sourceField (E := E)) j
    let B := (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value
    let g := sourceRGPairing T.native T.shells j
    let V : SourceWord → Raw := fun p n a y => T.signedLatticeReadout j n a y p.get
    coefficientRgSourceTaylorReadout (fun A =>
      sourceRGOutgoingWickTerm g c (fun _ => sourceRGRawAdd B (δ A)) α x u) e =
      allocate l V (fun K => sourceRGOutgoingWickTerm g c K α x u) := by
  classical
  intro e δ B g V
  rcases u with ⟨π, z, h⟩
  let y := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)
  let a (i : Fin (r+1)) (t : Fin (c.family.words i).length) := (y ((c.family.words i).get t)).1
  let p (i : Fin (r+1)) (t : Fin (c.family.words i).length) := (y ((c.family.words i).get t)).2
  let n (i : Fin (r+1)) := (c.family.words i).length
  let f (i : Fin (r+1)) (A : CoefficientRgFiniteSource E) :=
    if c.mask i (a i) then B (n i) (a i) (p i) + δ A (n i) (a i) (p i) else 0
  let C := jetKernelOneStepCovariance g.value z
  let prefactor := ((c.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)) *
    jetKernelOneStepDatumNormalization c.family * renormalizedVertexBBFChannel c.family C h.1.val h.2.val
  let v (a : CoefficientRgEdge) : CoefficientRgFiniteSource E :=
    if h : a ∈ E then Pi.single (⟨a,h⟩ : E) 1 else 0
  have hv (a : E) : v a = Pi.single a 1 := by simp [v, a.property]
  have hv' : (fun t => Pi.single (e t) (1 : ℂ)) = v ∘ l.get := funext fun t => (hv (e t)).symm
  have hf (i : Fin (r+1)) : AnalyticAt ℂ (f i) 0 := by
    unfold f
    split_ifs
    · exact analyticAt_const.add (ha _ _ _)
    · exact analyticAt_const
  have hRow (A : CoefficientRgFiniteSource E) :
      sourceRGOutgoingWickTerm g c (fun _ => sourceRGRawAdd B (δ A)) α x (π,z,h) =
        prefactor • ∏ i, f i A := by
    simp only [sourceRGOutgoingWickTerm, prefactor, C, smul_eq_mul]
    have hProd : jetKernelOneStepInputProduct c.family
        (sourceRGRawMaskedInput c.family c.mask (fun _ => sourceRGRawAdd B (δ A))) y =
          ∏ i, f i A := rfl
    rw [hProd]
    ring
  unfold coefficientRgSourceTaylorReadout allocate
  rw [funext hRow, iteratedFDeriv_const_smul_apply'
    (Finset.univ.analyticAt_fun_prod (fun i _ => hf i)).contDiffAt]
  simp only [smul_apply, smul_eq_mul]
  rw [iteratedFDeriv_prod_eq_sourceAllocations _ hf, Finset.mul_sum, hv']
  apply congrArg (fun t : ℂ => (l.length.factorial : ℂ)⁻¹ * t)
  refine Finset.sum_congr rfl fun o _ => ?_
  let M := Finset.univ.image o
  have ho (i : Fin (r+1)) : i ∈ M ↔ ∃ t, o t = i := by simp [M]
  have hSlot (i : Fin (r+1)) :
      sourceDirectionalDerivative (sourceAllocatedDirections o (v ∘ l.get) i) (f i) 0 =
        ((subword l o i).length.factorial : ℂ) *
          (if c.mask i (a i) then V (subword l o i) (n i) (a i) (p i) else 0) := by
    have hOld := q8Slot_of_analytic T j l hl v hv M o ho i (n i) (a i) (p i) (c.mask i (a i)) (ha _ _ _)
    refine (?_ : _ = _).trans hOld
    by_cases hp : c.mask i (a i)
    · by_cases hi : i ∈ M
      · have hdirs : sourceAllocatedDirections o (v ∘ l.get) i ≠ [] := by
          obtain ⟨t, ht⟩ := (ho i).mp hi
          exact fun hn => ((sourceAllocatedDirections_eq_nil_iff o _ i).mp hn t) ht
        simpa only [f, hp, hi, ite_true] using
          sourceDirectionalDerivative_add_const_of_nonempty _ hdirs (B (n i) (a i) (p i))
            (fun A => δ A (n i) (a i) (p i)) (ha _ _ _)
      · have hdirs : sourceAllocatedDirections o (v ∘ l.get) i = [] :=
          (sourceAllocatedDirections_eq_nil_iff o _ i).mpr fun t ht => hi ((ho i).mpr ⟨t,ht⟩)
        have hzero : δ 0 = fun _ _ _ => 0 :=
          sourceRGSourceFieldDifference_zero T.native T.shells T.prescription T.compensated _
            (T.sourceField_zero E) j
        simp only [f, hp, hi, ite_true, ite_false, hdirs, sourceDirectionalDerivative, hzero, add_zero, B]
    · simp only [f, hp, ite_false]
  simp_rw [hSlot]
  rw [Finset.prod_mul_distrib]
  change _ = _
  simp only [sourceRGOutgoingWickTerm, jetKernelOneStepInputProduct, sourceRGRawMaskedInput, prefactor]
  ring

end TiltedIsing.Impl.RG

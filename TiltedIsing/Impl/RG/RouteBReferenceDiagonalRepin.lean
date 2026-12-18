-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Bilinear
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningTranslation
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingCharge
import Mathlib.Tactic

/-! # Moving the singleton pin to the first retained field -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- At zero transfer the diagonal colour contraction can be read with the
first retained field pinned. The source shifts by the old position of
that field, and the surviving Fermi character is one. -/
theorem routeB_diagonalColor_hasSum_repinned_of_covariant
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum r) (U : SourceWord → Raw)
    (hU : PhysicalT2SourceCovariant p U)
    (root : Fin r) (e : CoefficientRgEdge) (i : Fin 2) :
    let a : Fin 2 → JetLeg := fun l => (![jetBlackLabel i, jetWhiteLabel i] l, JetMultiIndex.zero)
    let row (x : Fin 2 → Pt) :=
      sourceRGRawColorContraction g r d (fun v => if v = root then U [e] else U [])
        2 a (fun l => x l + anchor e)
    Summable (fun x => ‖row x‖) →
    HasSum (fun u : Pt × Pt =>
      sourceRGRawColorContraction g r d
        (fun v => if v = root then U [physicalT2ShiftEdge (-u.1) e] else U [])
        2 a ![0,u.2]) (∑' x, row x) := by
  classical
  intro a row hMass
  let E : (Fin 2 → Pt) ≃ Pt × Pt :=
    { toFun := fun x => (x 0 + anchor e, x 1 - x 0)
      invFun := fun u => ![u.1 - anchor e, u.2 + (u.1 - anchor e)]
      left_inv := by
        intro x
        funext l
        fin_cases l <;> simp <;> abel
      right_inv := by
        intro u
        apply Prod.ext <;> simp }
  have hmom : jetWordMomentum p a = 0 := by
    apply jetWordMomentum_eq_zero_of_referenceFlavorNeutral
    fin_cases i <;> decide
  refine (E.symm.hasSum_iff.mpr hMass.of_norm.hasSum).congr_fun fun u => ?_
  let t := -u.1
  have hK (v : Fin r) : SourceRGRawTranslates p t
      (if v = root then U [physicalT2ShiftEdge t e] else U [])
      (if v = root then U [e] else U []) := by
    by_cases hv : v = root
    · simpa only [hv, if_true, List.map_cons, List.map_nil] using hU t [e]
    · simpa only [hv, if_false, List.map_nil] using hU t []
  have h := sourceRGRawColorContraction_translate g t d hK 2 a
    (fun l => E.symm u l + anchor e)
  have hPosition : (fun l : Fin 2 => E.symm u l + anchor e + t) = ![0,u.2] := by
    funext l
    fin_cases l <;> simp [E, t] <;> abel
  rwa [hPosition, hmom, show renormalizedLatticeCharacter 0 t = 1 by
    simp [renormalizedLatticeCharacter, sourceMomentumDot], mul_one] at h

/-- At positive depth the reinserted contact contributes only to the
carry. A proper unary colour sees the normalized remainder directly. -/
theorem Item5PrimitivePrefix.sourcePrepared_self_eq_normalizedRemainder
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : CoefficientRgEdge)
    (d : JetKernelOneStepCanonicalSelfIndex) (a : Fin 2 → JetLeg) (x : Fin 2 → Pt) :
    let ζ := 1 + KernelChart.z (X.state (j+1)).1
    sourceRGRawColorContraction (X.paired (j+1)) 1 d.datum
      (fun _ => X.sourcePrepared (j+1) [e]) 2 a x =
    sourceRGRawColorContraction (X.paired (j+1)) 1 d.datum
      (fun _ => sourceRGRawNormalize ζ (X.sourcePrefix (j+1) (e,[]))) 2 a x := by
  intro ζ
  by_cases hExt : 2 = d.datum.external
  · have hDegree : (d.datum.family.words 0).length ≠ 2 := by
      have h := d.datum.total_degree
      simp only [Fin.sum_univ_one] at h
      rw [d.datum.length]
      have hPairs := d.pairs_pos
      omega
    have hMasked :
        sourceRGRawMaskedInput d.datum.family d.datum.mask (fun _ => X.sourcePrepared (j+1) [e]) =
        sourceRGRawMaskedInput d.datum.family d.datum.mask
          (fun _ => sourceRGRawNormalize ζ (X.sourcePrefix (j+1) (e,[]))) := by
      funext v β y
      have hv : v = 0 := Fin.eq_zero v
      subst v
      unfold sourceRGRawMaskedInput
      simp only [sourcePrepared, KernelChart.sourceInput, Nat.succ_ne_zero, ne_eq,
        not_false_eq_true, and_self, ite_true, sourceRGRawAdd]
      have hLocal : sourceLocal e (X.source (j+1) e) (d.datum.family.words 0).length β y = 0 := by
        simp only [sourceLocal, liftBilinear, sourceRGRawSector, dite_eq_right hDegree]
      rw [hLocal, add_zero]
    unfold sourceRGRawColorContraction
    rw [hMasked]
  · change (if h : 2 = d.datum.external then _ else 0) =
      (if h : 2 = d.datum.external then _ else 0)
    rw [dite_eq_right hExt, dite_eq_right hExt]

end TiltedIsing.Impl.RG.Packet3

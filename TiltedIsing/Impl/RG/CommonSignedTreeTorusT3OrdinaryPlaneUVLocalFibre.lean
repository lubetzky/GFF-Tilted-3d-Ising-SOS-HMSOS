-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryPlaneUVCarry
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import Mathlib.Tactic

/-! # The independent plane quartic input and its shell-zero contraction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann MeasureTheory

/-- At shell zero the plane quartic is the unconverted outer coefficient
plus the two contracted parts of the independently cut UV correction.
The initial kinetic subtraction has degree two. -/
theorem physicalT3_ordinaryPlanePrepared_zero_quartic_eq_outer_add_correction
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (F : PhysicalT3PlanePrefixCutoff) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {p} (gc : JetKernelOneStepPairingData p) (outer : SourceWord → Raw)
    (a : Fin 4 → JetLeg) (x : Fin 4 → Pt) :
    let H := fun k => (PhysicalT2BulkHistory.state A V k).1
    let C := F.correction
    physicalT3PlanePrepared (physicalKernelChart A false) F H l gc outer 0 [] 4 a x =
      (outer [] 4 a x + ∑ d : C.self, C.fieldDatum gc d.val.datum outer [] 4 a x) +
        ∑ d : C.branch, C.fieldDatum gc d.val.2 outer [] 4 a x := by
  intro H C
  have hz : KernelChart.z (H 0) = 0 := rfl
  have hkin :
      ((((physicalKernelChart A false).kin 0 0).smul (-1)).value 4 a x) = 0 := by
    simp [physicalKernelChart, KernelChart.kin, KernelChart.embed, JetKernel.smul,
      JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic,
      jetLocalQuartic, JetKernel.onsite]
  simp only [physicalT3PlanePrepared, physicalT3PlanePrepare, physicalT3PlanePrepareBefore,
    physicalT3PlanePrepareLocal, sourceRGRawAdd, sourceRGRawNormalize, hz, hkin, add_zero,
    inv_one, one_pow, one_mul, ite_true, JetKernel.zero]
  rfl

/-- A unary BBF channel with one contracted pair uses the residual
one-by-one determinant of the independent plane covariance. -/
theorem physicalT3_unaryOnePairChannel_eq_pairing
    (a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2)) (C : Matrix (Fin 1) (Fin 1) ℂ)
    (S : Finset (ForestPair (Fin 1))) (hS : S ∈ wickSpanningTrees (V := Fin 1))
    (c : ContractionHistory 1 S.toList.length) :
    renormalizedVertexBBFChannel a C S c = a.wickSign * C 0 0 := by
  have hcard := wickSpanningTrees_card hS
  have h0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
  have hr : S.toList.length = 0 := by simp [h0]
  have hEmpty {r : ℕ} (h : r = 0) (c' : ContractionHistory 1 r) :
      contractionHistorySign c' = 1 ∧ contractionCovarianceProduct C c' = 1 := by
    subst r
    exact ⟨rfl, rfl⟩
  obtain ⟨hsign, hc⟩ := hEmpty hr c
  let e := finCongr (show 1 - S.toList.length = 1 by simp [hr])
  have hdet (t : S → ℝ) : (wickResidualMatrix S a.blackVertex a.whiteVertex C t c).det = C 0 0 := by
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, wickResidualMatrix]
    rw [Subsingleton.elim (a.blackVertex _) (a.whiteVertex _), forestInterpolation_diag]
    simp only [Complex.ofReal_one, one_mul]
    congr 1 <;> apply Subsingleton.elim
  simp only [renormalizedVertexBBFChannel, hc, hsign,
    Units.val_one, Int.cast_one, mul_one, hdet, renormalizedExternalVectors_monomial,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hvol : volume (Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)) = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  rw [setIntegral_const]
  simp [measureReal_def, hvol]

/-- The independent upper plane address of the empty-word quartic
fibre has the original output-permutation sign, the Wick sign, and the
plane entry between the two contracted sites. Its ordered raw weight
has exactly the inverse input quartic factorial. -/
theorem physicalT3_ordinaryPlaneUVLocal_vertexFactor_eq_pairing
    {a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2)}
    {S : Finset (Fin (1 + 1) → JetLeg × Pt)}
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (v : PhysicalT3ProductionVertex a [] S) (ha : (a.words 0).length = 4) :
    physicalT3PlaneVertexFactor g v =
      ((Equiv.Perm.sign v.2.1 : ℂ) * a.wickSign / (Nat.factorial 4 : ℂ)) *
        g (v.2.2.1.val 0) (v.2.2.1.val 1) := by
  rw [physicalT3PlaneVertexFactor, physicalT3_unaryOnePairChannel_eq_pairing _ _ _ v.2.2.2.1.property]
  have hf (i : Fin 1) : (subword ([] : SourceWord) v.1 i).length = 0 := rfl
  have hlen (i : Fin 1) : (a.words i).length = 4 := (Subsingleton.elim i 0) ▸ ha
  have hnorm : jetKernelOneStepDatumNormalization a = (2 : ℂ) / 24 := by
    simp [jetKernelOneStepDatumNormalization, hlen, Nat.factorial]
  rw [hnorm]
  simp only [jetKernelOneStepCovariance, show Fin.castAdd 1 (0 : Fin 1) = 0 from rfl,
    show Fin.natAdd 1 (0 : Fin 1) = 1 from rfl]
  norm_num [physicalT3CutoffVertexFactor, hf, Nat.factorial]
  ring

/-- At the mixed-flavour quartic used in the shell-zero test, the
coincident black sites remove the original outer carry. The plane
value still contains the two cut UV covariance-correction sums, with
their native signs, before the outgoing local test is applied. -/
theorem physicalT3_ordinaryPlanePrepared_zero_mixedQuartic_eq_compensation_add_correction_of_blackCollision
    [LinearOrder FieldOccurrence] {d : ℕ}
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (F : PhysicalT3PlanePrefixCutoff) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {p} (gc : JetKernelOneStepPairingData p) (J : JetKernel p)
    (sites : ℕ ≃ Lozenge.HexCoord) (orders : Finset ℕ)
    (read : ℕ → SourceWord → Finset (Fin (2 * d)) → ℂ) (x : Fin 4 → Pt)
    (hx : x 0 = x 2) :
    let a : Fin 4 → JetLeg := ![(jetBlackLabel 0, JetMultiIndex.zero),
      (jetWhiteLabel 0, JetMultiIndex.zero), (jetBlackLabel 1, JetMultiIndex.zero),
      (jetWhiteLabel 1, JetMultiIndex.zero)]
    let H := fun k => (PhysicalT2BulkHistory.state A V k).1
    let outer := physicalT3PlaneOuterRaw J sites orders read
    let C := F.correction
    physicalT3PlanePrepared (physicalKernelChart A false) F H l gc outer 0 [] 4 a x =
      (J.value 4 a x + ∑ t : C.self, C.fieldDatum gc t.val.datum outer [] 4 a x) +
        ∑ t : C.branch, C.fieldDatum gc t.val.2 outer [] 4 a x := by
  intro a H outer C
  rw [physicalT3_ordinaryPlanePrepared_zero_quartic_eq_outer_add_correction]
  have ho : outer [] 4 a x = J.value 4 a x :=
    physicalT3_ordinaryPlaneOuter_mixedQuartic_eq_compensation_of_blackCollision
      J sites orders read x hx
  rw [ho]

/-- The independent plane coefficient of a fixed shell-zero upper
address with one pair, an empty word and a quartic child. The outgoing
sites coincide, so its local test uses only the constant. This
coefficient multiplies that on-site test in the ordered exterior
readout, with the output factorial divided out once. -/
theorem physicalT3_ordinaryPlaneUVLocal_quartic_coefficient_of_mask
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (F : PhysicalT3PlanePrefixCutoff) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {p} (gc : JetKernelOneStepPairingData p) (outer : SourceWord → Raw)
    {a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2)}
    {S : Finset (Fin (1 + 1) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S) (ha : (a.words 0).length = 4)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop) (root : Pt) :
    let Y := physicalT3PlaneChildWord (jetQuadraticWord 1 JetMultiIndex.zero) (fun _ => root) v 0
    let α (j : Fin 4) := (Y (Fin.cast ha.symm j)).1
    let x (j : Fin 4) := (Y (Fin.cast ha.symm j)).2
    let D := physicalKernelChart A false
    let H := fun k => (PhysicalT2BulkHistory.state A V k).1
    let g := (D.pair (H 0)).value
    let U := physicalT3PlanePrepared D F H l gc outer 0
    let C := F.correction
    mask 0 (Prod.fst ∘ Y) →
    ((Nat.factorial 2 : ℂ)⁻¹ * physicalT3PlaneVertexFactor g v) *
        sourceRGRawMaskedInput a mask (fun _ => U []) 0 (Prod.fst ∘ Y) (Prod.snd ∘ Y) =
      ((Equiv.Perm.sign v.2.1 : ℂ) * a.wickSign / ((Nat.factorial 2 : ℂ) * (Nat.factorial 4 : ℂ))) *
        g (v.2.2.1.val 0) (v.2.2.1.val 1) *
        ((outer [] 4 α x + ∑ d : C.self, C.fieldDatum gc d.val.datum outer [] 4 α x) +
          ∑ d : C.branch, C.fieldDatum gc d.val.2 outer [] 4 α x) := by
  intro Y α x D H g U C hmask
  have hdegree {n : ℕ} (hn : n = 4) (q : Fin n → JetLeg) (z : Fin n → Pt) :
      U [] n q z = U [] 4 (q ∘ Fin.cast hn.symm) (z ∘ Fin.cast hn.symm) := by
    subst n
    rfl
  have hU : sourceRGRawMaskedInput a mask (fun _ => U []) 0 (Prod.fst ∘ Y) (Prod.snd ∘ Y) =
      U [] 4 α x := by
    rw [sourceRGRawMaskedInput, ite_eq_left hmask]
    exact hdegree ha (Prod.fst ∘ Y) (Prod.snd ∘ Y)
  have hval : U [] 4 α x =
      (outer [] 4 α x + ∑ d : C.self, C.fieldDatum gc d.val.datum outer [] 4 α x) +
        ∑ d : C.branch, C.fieldDatum gc d.val.2 outer [] 4 α x :=
    physicalT3_ordinaryPlanePrepared_zero_quartic_eq_outer_add_correction
      A V F l gc outer α x
  rw [hU, hval, physicalT3_ordinaryPlaneUVLocal_vertexFactor_eq_pairing g v ha]
  ring

/-- With the physical compensator, the collided mixed-flavour quartic
has neither an original outer carry nor a compensator carry. The
independently contracted UV terms account for its entire plane value. -/
theorem physicalT3_ordinaryPlanePrepared_zero_mixedQuartic_eq_correction_of_blackCollision
    [LinearOrder FieldOccurrence] {d : ℕ}
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (F : PhysicalT3PlanePrefixCutoff) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {p} (gc : JetKernelOneStepPairingData p) (s₀ : ℝ) (z : PhysicalChartParameter)
    (sites : ℕ ≃ Lozenge.HexCoord) (orders : Finset ℕ)
    (read : ℕ → SourceWord → Finset (Fin (2 * d)) → ℂ) (x : Fin 4 → Pt)
    (hx : x 0 = x 2) :
    let a : Fin 4 → JetLeg := ![(jetBlackLabel 0, JetMultiIndex.zero),
      (jetWhiteLabel 0, JetMultiIndex.zero), (jetBlackLabel 1, JetMultiIndex.zero),
      (jetWhiteLabel 1, JetMultiIndex.zero)]
    let H := fun k => (PhysicalT2BulkHistory.state A V k).1
    let J := JetKernel.localize p s₀ (coefficientRgCompensatingJet z)
    let outer := physicalT3PlaneOuterRaw J sites orders read
    let C := F.correction
    physicalT3PlanePrepared (physicalKernelChart A false) F H l gc outer 0 [] 4 a x =
      (∑ t : C.self, C.fieldDatum gc t.val.datum outer [] 4 a x) +
        ∑ t : C.branch, C.fieldDatum gc t.val.2 outer [] 4 a x := by
  intro a H J outer C
  have hJ : J.value 4 a x = 0 := by
    simp [J, coefficientRgCompensatingJet, JetKernel.localize, JetKernel.add, JetKernel.finSum,
      jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite]
  have h := physicalT3_ordinaryPlanePrepared_zero_mixedQuartic_eq_compensation_add_correction_of_blackCollision
    A V F l gc J sites orders read x hx
  change physicalT3PlanePrepared (physicalKernelChart A false) F H l gc outer 0 [] 4 a x =
    (J.value 4 a x + ∑ t : C.self, C.fieldDatum gc t.val.datum outer [] 4 a x) +
      ∑ t : C.branch, C.fieldDatum gc t.val.2 outer [] 4 a x at h
  simpa only [hJ, zero_add] using h

end TiltedIsing.Impl.RG.Packet3

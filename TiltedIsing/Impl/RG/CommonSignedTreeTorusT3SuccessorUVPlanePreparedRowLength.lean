-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneCorrectionRowLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlanePrepared
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3GroupedOrdinaryPrimitive
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryPlaneUVLocalFibre
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneRawChildPinnedMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneScalarDegreeMass
import Mathlib.Tactic

/-! # Length reserves on the literal shell-zero plane preparation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- A datum at its own exterior degree reads the original production vertex. -/
theorem PhysicalT3PlaneShellCutoff.fieldDatumRows_eq_vertex
    (F : PhysicalT3PlaneShellCutoff) {p} (g : JetKernelOneStepPairingData p)
    (R : PhysicalT3PlaneCoefficientRows) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (b : Fin d.external → JetLeg) (y : Fin d.external → Pt) :
    F.fieldDatumRows g d R [] d.external b y =
      physicalT3PlaneVertexRows d.family [] (F.internal d.pairs) d.mask g.value (fun _ => R) b y := by
  unfold fieldDatumRows
  split
  · rename_i h
    have hh : h = rfl := Subsingleton.elim _ _
    cases hh
    rfl
  · contradiction

private theorem reservedMass_cast {R T : PhysicalT3PlaneRows} (h : R = T)
    (L : T.Index → ℝ) (s c : ℝ) :
    R.reservedMass (fun j => L (cast (congrArg PhysicalT3PlaneRows.Index h) j)) s c =
      T.reservedMass L s c := by
  cases h
  rfl

/-- The length on an original field datum is the length of its
underlying correction row at the matching exterior degree. -/
@[expose] noncomputable def PhysicalT3PlaneShellCutoff.fieldDatumRowLength
    (F : PhysicalT3PlaneShellCutoff) {p} (g : JetKernelOneStepPairingData p)
    (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (y : Fin m → Pt), (R [] m b y).Index → ℝ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (n : ℕ)
    (b : Fin n → JetLeg) (y : Fin n → Pt) :
    (F.fieldDatumRows g d R [] n b y).Index → ℝ :=
  if h : n = d.external then
    by
      subst n
      exact fun j => physicalT3PlaneCorrectionRowLength d.family (F.internal d.pairs) d.mask g.value
        R L b y (cast (congrArg PhysicalT3PlaneRows.Index (F.fieldDatumRows_eq_vertex g R d b y)) j)
  else fun _ => 0

private theorem PhysicalT3PlaneShellCutoff.fieldDatumRowLength_eq
    (F : PhysicalT3PlaneShellCutoff) {p} (g : JetKernelOneStepPairingData p)
    (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (y : Fin m → Pt), (R [] m b y).Index → ℝ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (b : Fin d.external → JetLeg) (y : Fin d.external → Pt) (s c : ℝ) :
    (F.fieldDatumRows g d R [] d.external b y).reservedMass
        (F.fieldDatumRowLength g R L d d.external b y) s c =
      (physicalT3PlaneVertexRows d.family [] (F.internal d.pairs) d.mask
        g.value (fun _ => R) b y).reservedMass
        (physicalT3PlaneCorrectionRowLength d.family (F.internal d.pairs) d.mask g.value R L b y) s c := by
  unfold fieldDatumRowLength
  rw [dite_eq_left rfl]
  exact reservedMass_cast (F.fieldDatumRows_eq_vertex g R d b y) _ s c

/-- The empty prepared word retains the carry and every self and
branching row. The two prescribed addresses have length zero. -/
@[expose] noncomputable def physicalT3PlanePreparedZeroRowLength
    (D : KernelChart) (F : PhysicalT3PlanePrefixCutoff) (H : (k : ℕ) → Hist k)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {p} (g : JetKernelOneStepPairingData p) (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (y : Fin m → Pt), (R [] m b y).Index → ℝ)
    (n : ℕ) (b : Fin n → JetLeg) (y : Fin n → Pt) :
    (physicalT3PlanePreparedRows D F H l g R 0 [] n b y).Index → ℝ :=
  fun j =>
    match j with
    | .inl (.inl (.inl (.inl carry))) => L n b y carry
    | .inl (.inl (.inl (.inr ⟨d,h⟩))) => F.correction.fieldDatumRowLength g R L d.val.datum n b y h
    | .inl (.inl (.inr ⟨d,h⟩)) => F.correction.fieldDatumRowLength g R L d.val.2 n b y h
    | .inl (.inr _) | .inr _ => 0

/-- Split the length-weighted absolute mass of the original prepared
rows without grouping any of their signed coefficients. -/
theorem physicalT3_planePreparedZero_reservedMass_eq_branches
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (F : PhysicalT3PlanePrefixCutoff) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {p} (g : JetKernelOneStepPairingData p) (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (y : Fin m → Pt), (R [] m b y).Index → ℝ)
    (n : ℕ) (b : Fin n → JetLeg) (y : Fin n → Pt) (s c : ℝ) :
    let D := physicalKernelChart A false
    let H (k : ℕ) := (PhysicalT2BulkHistory.state A V k).1
    let C := F.correction
    (physicalT3PlanePreparedRows D F H l g R 0 [] n b y).reservedMass
        (physicalT3PlanePreparedZeroRowLength D F H l g R L n b y) s c =
      (R [] n b y).reservedMass (L n b y) s c +
        (∑ d : C.self, (C.fieldDatumRows g d.val.datum R [] n b y).reservedMass
          (C.fieldDatumRowLength g R L d.val.datum n b y) s c) +
        (∑ d : C.branch, (C.fieldDatumRows g d.val.2 R [] n b y).reservedMass
          (C.fieldDatumRowLength g R L d.val.2 n b y) s c) := by
  intro D H C
  let R₀ := R [] n b y
  let S (d : C.self) := C.fieldDatumRows g d.val.datum R [] n b y
  let B (d : C.branch) := C.fieldDatumRows g d.val.2 R [] n b y
  let : Fintype R₀.Index := R₀.finite
  let selfFinite (d : C.self) : Fintype (S d).Index := (S d).finite
  let branchFinite (d : C.branch) : Fintype (B d).Index := (B d).finite
  let rows := physicalT3PlanePreparedRows D F H l g R 0 [] n b y
  let I := (((R₀.Index ⊕ (Σ d, (S d).Index)) ⊕ (Σ d, (B d).Index)) ⊕ Unit) ⊕ Unit
  let term (j : I) :=
    ENNReal.ofReal (Real.exp (c * Real.sqrt (s *
      physicalT3PlanePreparedZeroRowLength D F H l g R L n b y j))) * ‖rows.amplitude j‖ₑ
  have hz : KernelChart.z (H 0) = 0 := rfl
  have hkin : (((D.kin 0 (KernelChart.z (H 0))).smul (-1)).value n b y) = 0 := by
    simp [hz, D, physicalKernelChart, KernelChart.kin, KernelChart.embed, JetKernel.smul,
      JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic,
      jetLocalQuartic, JetKernel.onsite]
  have hloc : physicalT3PlanePrepareLocal D (H 0) (l 0) [] n b y = 0 := by
    simp [physicalT3PlanePrepareLocal, JetKernel.zero]
  have hratio : ((1 + KernelChart.z (H 0))⁻¹ ^ (n / 2 : ℕ)) = 1 := by simp [hz]
  change (∑ j ∈ @Finset.univ I rows.finite, term j) = _
  rw [show @Finset.univ I rows.finite = (Finset.univ : Finset I) from
    congrArg (@Finset.univ I) (Subsingleton.elim _ _)]
  simp only [I, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_unique, term,
    physicalT3PlanePreparedZeroRowLength, rows, physicalT3PlanePreparedRows,
    physicalT3PlanePrepareRows, PhysicalT3PlaneShellCutoff.fieldRows,
    PhysicalT3PlaneRows.add, PhysicalT3PlaneRows.bind, PhysicalT3PlaneRows.scale,
    PhysicalT3PlaneRows.single, Sum.elim_inl, Sum.elim_inr, hratio, hkin, hloc,
    one_mul, enorm_zero, mul_zero, add_zero]
  rfl

/-- Spatial and jet weights on the reserved mass of the original
ordered plane row, with a single specified outgoing occurrence fixed. -/
@[expose] noncomputable def uvPlanePinnedReservedMass
    (R : PhysicalT3PlaneCoefficientRows) {n : ℕ}
    (L : ∀ (b : Fin n → JetLeg) (y : Fin n → Pt), (R [] n b y).Index → ℝ)
    (κ s c : ℝ) (pin : Fin n) (site : Pt) : ℝ≥0∞ :=
  ∑' v : {v : Fin n → JetLeg × Pt // (v pin).2 = site},
    ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val) * jetPositionWeight κ s (Prod.snd ∘ v.val)) *
      (R [] n (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)).reservedMass
        (L (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)) s c

/-- The contribution at a fixed assignment and correction vertex,
with the slice's original mask and individual child lengths. -/
@[expose] noncomputable def uvPlaneCorrectionLayoutTerm {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (S : Finset (Fin (q+q) → JetLeg × Pt))
    (mask : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (y : Fin m → Pt), (R [] m b y).Index → ℝ)
    (κ s c : ℝ) (v : Fin n → JetLeg × Pt) (vertex : PhysicalT3ProductionVertex a [] S) : ℝ≥0∞ :=
  let word (i : Fin (r+1)) := physicalT3PlaneChildWord (Prod.fst ∘ v) (Prod.snd ∘ v) vertex i
  let raw (i : Fin (r+1)) := R [] (a.words i).length (Prod.fst ∘ word i) (Prod.snd ∘ word i)
  letI _rawFinite i : Fintype (raw i).Index := (raw i).finite
  if ∀ i, mask i (Prod.fst ∘ word i) then
    ∑ j : (i : Fin (r+1)) → (raw i).Index,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s *
        ((∑ i, L _ (Prod.fst ∘ word i) (Prod.snd ∘ word i) (j i)) +
          physicalT3PlaneVertexSelectedLength vertex))) *
        jetPositionWeight κ s (Prod.snd ∘ v) * s ^ jetWordOrder (Prod.fst ∘ v)) *
        ‖physicalT3PlaneVertexFactor g vertex * ∏ i, (raw i).amplitude (j i)‖ₑ
  else 0

/-- The original output permutation and contraction history specify one
layout. The sum is over the actual ordered internal and pinned output
assignments, including the length of every child history. -/
@[expose] noncomputable def uvPlaneCorrectionLayoutReservedMass
    (F : PhysicalT3PlaneShellCutoff) {p} (g : JetKernelOneStepPairingData p)
    (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (y : Fin m → Pt), (R [] m b y).Index → ℝ)
    (κ s c : ℝ) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (π : Equiv.Perm (Fin d.external))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (pin : Fin d.external) (site : Pt) : ℝ≥0∞ :=
  let S := F.internal d.pairs
  ∑' v : {v : Fin d.external → JetLeg × Pt // (v pin).2 = site}, ∑ z : S,
    uvPlaneCorrectionLayoutTerm d.family S d.mask g.value R L κ s c v.val ⟨Fin.elim0,π,z,h⟩

private theorem planeCorrectionVertex_reservedMass_eq_layoutSum {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (S : Finset (Fin (q+q) → JetLeg × Pt))
    (mask : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (y : Fin m → Pt), (R [] m b y).Index → ℝ)
    (κ s c : ℝ) (hs : 0 ≤ s) (v : Fin n → JetLeg × Pt) :
    let b := Prod.fst ∘ v
    let y := Prod.snd ∘ v
    let rows := physicalT3PlaneVertexRows a [] S mask g (fun _ => R) b y
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    ENNReal.ofReal (s ^ jetWordOrder b * jetPositionWeight κ s y) *
        rows.reservedMass (physicalT3PlaneCorrectionRowLength a S mask g R L b y) s c =
      ∑ l : Equiv.Perm (Fin n) × H, ∑ z : S,
        uvPlaneCorrectionLayoutTerm a S mask g R L κ s c v ⟨Fin.elim0,l.1,z,l.2⟩ := by
  intro b y rows H
  have h := physicalT3PlaneCorrectionRow_reservedMass_eq a S mask g R L b y s c
  change ENNReal.ofReal (s ^ jetWordOrder b * jetPositionWeight κ s y) *
    (physicalT3PlaneVertexRows a [] S mask g (fun _ => R) b y).reservedMass
      (physicalT3PlaneCorrectionRowLength a S mask g R L b y) s c = _
  rw [h, Finset.mul_sum]
  let term := uvPlaneCorrectionLayoutTerm a S mask g R L κ s c v
  trans (∑ j : PhysicalT3ProductionVertex a [] S, term j)
  · apply Finset.sum_congr rfl
    intro j _
    dsimp only [term, uvPlaneCorrectionLayoutTerm, b, y]
    split_ifs
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [ENNReal.ofReal_mul (pow_nonneg hs _)]
      have hW : 0 ≤ jetPositionWeight κ s (Prod.snd ∘ v) := Real.exp_nonneg _
      rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) hW),
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
      ac_rfl
    · exact mul_zero _
  · let : Unique (Fin ([] : SourceWord).length → Fin (r+1)) :=
      inferInstanceAs (Unique (Fin 0 → Fin (r+1)))
    simp only [PhysicalT3ProductionVertex, Fintype.sum_prod_type, Fintype.sum_unique, term]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem planeCorrectionVertex_pinnedReservedMass_eq_layoutSum {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (S : Finset (Fin (q+q) → JetLeg × Pt))
    (mask : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (y : Fin m → Pt), (R [] m b y).Index → ℝ)
    (κ s c : ℝ) (hs : 0 ≤ s) (pin : Fin n) (site : Pt) :
    let Y := {v : Fin n → JetLeg × Pt // (v pin).2 = site}
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let F (v : Y) :=
      let b := Prod.fst ∘ v.val
      let y := Prod.snd ∘ v.val
      ENNReal.ofReal (s ^ jetWordOrder b * jetPositionWeight κ s y) *
        (physicalT3PlaneVertexRows a [] S mask g (fun _ => R) b y).reservedMass
          (physicalT3PlaneCorrectionRowLength a S mask g R L b y) s c
    (∑' v : Y, F v) =
      ∑ π : Equiv.Perm (Fin n), ∑ h : H, ∑' v : Y, ∑ z : S,
        uvPlaneCorrectionLayoutTerm a S mask g R L κ s c v.val ⟨Fin.elim0,π,z,h⟩ := by
  intro Y H F
  let P := Equiv.Perm (Fin n) × H
  let term (v : Y) (l : P) := ∑ z : S,
    uvPlaneCorrectionLayoutTerm a S mask g R L κ s c v.val ⟨Fin.elim0,l.1,z,l.2⟩
  have hterm (v : Y) : F v = ∑ l : P, term v l :=
    planeCorrectionVertex_reservedMass_eq_layoutSum a S mask g R L κ s c hs v.val
  simp_rw [hterm, ← tsum_fintype (L := SummationFilter.unconditional P)]
  rw [ENNReal.tsum_comm, tsum_fintype]
  exact Fintype.sum_prod_type _

/-- Reindex the pinned sum of one literal finite field datum by its
original layouts. Every internal mask and dependent child address stays
in its original fibre. -/
theorem uvPlaneCorrectionDatum_pinnedReservedMass_eq_layoutSum
    (F : PhysicalT3PlaneShellCutoff) {p} (g : JetKernelOneStepPairingData p)
    (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (y : Fin m → Pt), (R [] m b y).Index → ℝ)
    (κ s c : ℝ) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (pin : Fin d.external) (site : Pt) (hs : 0 ≤ s) :
    uvPlanePinnedReservedMass (F.fieldDatumRows g d R) (F.fieldDatumRowLength g R L d _) κ s c pin site =
      ∑ π, ∑ h, uvPlaneCorrectionLayoutReservedMass F g R L κ s c d π h pin site := by
  unfold uvPlanePinnedReservedMass
  simp_rw [PhysicalT3PlaneShellCutoff.fieldDatumRowLength_eq]
  exact @planeCorrectionVertex_pinnedReservedMass_eq_layoutSum r d.pairs d.external d.family
    (F.internal d.pairs) d.mask g.value R L κ s c hs pin site

end TiltedIsing.Impl.RG.Packet3

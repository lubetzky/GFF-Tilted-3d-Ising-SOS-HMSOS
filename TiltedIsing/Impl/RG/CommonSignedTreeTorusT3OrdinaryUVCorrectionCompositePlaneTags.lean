-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryPlaneUVLocalFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedNativeRows
import Mathlib.Tactic

/-! # Primitive multidegrees through the plane correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The ordered raw coefficients before evaluating the primitive tags.
A child may carry the entire multidegree of a connected fast history. -/
abbrev PhysicalT3PolynomialRaw (ι : Type*) :=
  SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → MvPolynomial (Option ι) ℂ

/-- At each native vertex, multiply the polynomial coefficients in their
original child slots, with the original position and colour masks. -/
@[expose] noncomputable def physicalT3PolynomialPlaneVertex {ι : Type*}
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s+1)) (q+q+n)) (w : SourceWord)
    (S : Finset (Fin (q+q) → JetLeg × Pt))
    (mask : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : PhysicalT3PolynomialRaw ι)
    (α : Fin n → JetLeg) (x : Fin n → Pt) : MvPolynomial (Option ι) ℂ := by
  classical
  exact ∑ v : PhysicalT3ProductionVertex a w S,
    MvPolynomial.C (physicalT3PlaneVertexFactor g v) *
      ∏ i, let y := physicalT3PlaneChildWord α x v i
        if mask i (Prod.fst ∘ y) then
          U (subword w v.1 i) (a.words i).length (Prod.fst ∘ y) (Prod.snd ∘ y)
        else 0

/-- Evaluating the tags commutes with the native plane contraction on
the same ordered addresses, without restricting child multidegrees. -/
theorem physicalT3_polynomialPlaneVertex_eval {ι : Type*}
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s+1)) (q+q+n))
    (heven : ∀ i, Even (a.words i).length) (w : SourceWord)
    (S : Finset (Fin (q+q) → JetLeg × Pt))
    (mask : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : PhysicalT3PolynomialRaw ι)
    (α : Fin n → JetLeg) (x : Fin n → Pt) (t : Option ι → ℂ) :
    MvPolynomial.eval t (physicalT3PolynomialPlaneVertex a w S mask g U α x) =
      physicalT3FiniteNativeContraction a w S mask g
        (fun w k b y => MvPolynomial.eval t (U w k b y)) α x := by
  classical
  rw [physicalT3FiniteNativeContraction_eq_productionSum a heven]
  unfold physicalT3PolynomialPlaneVertex physicalT3ProductionVertexWeight
    physicalT3PlaneVertexFactor jetKernelOneStepInputProduct
  simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod]
  apply Finset.sum_congr rfl
  intro v _
  have h (i : Fin (s+1)) :
      let y := physicalT3PlaneChildWord α x v i
      MvPolynomial.eval t (if mask i (Prod.fst ∘ y) then
        U (subword w v.1 i) (a.words i).length (Prod.fst ∘ y) (Prod.snd ∘ y) else 0) =
      sourceRGRawMaskedInput a mask
        (fun j k b x => MvPolynomial.eval t (U (subword w v.1 j) k b x))
        i (Prod.fst ∘ y) (Prod.snd ∘ y) := by
    dsimp only
    unfold sourceRGRawMaskedInput
    split_ifs <;> simp
  simp_rw [h]
  simp only [physicalT3PlaneChildWord, physicalT3PlaneOccurrences, Function.comp_def]
  ring

/-- Extracting a coefficient at a native vertex distributes the
target multidegree over its ordered children by the finite product
convolution. Each child contributes its own polynomial coefficient. -/
theorem physicalT3_polynomialPlaneVertex_coeff {ι : Type*} [DecidableEq ι]
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s+1)) (q+q+n)) (w : SourceWord)
    (S : Finset (Fin (q+q) → JetLeg × Pt))
    (mask : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : PhysicalT3PolynomialRaw ι)
    (α : Fin n → JetLeg) (x : Fin n → Pt) (ν : Option ι →₀ ℕ) :
    (physicalT3PolynomialPlaneVertex a w S mask g U α x).coeff ν =
      ∑ v : PhysicalT3ProductionVertex a w S, physicalT3PlaneVertexFactor g v *
        (∏ i : Fin (s+1), let y := physicalT3PlaneChildWord α x v i
          if mask i (Prod.fst ∘ y) then
            U (subword w v.1 i) (a.words i).length (Prod.fst ∘ y) (Prod.snd ∘ y)
          else 0).coeff ν := by
  classical
  simp [physicalT3PolynomialPlaneVertex, MvPolynomial.coeff_C_mul]

/-- The degree-four gate and the independent internal cutoff keep the
same native self and branching data when the lower input is polynomial. -/
@[expose] noncomputable def physicalT3PolynomialPlaneDatum {ι : Type*}
    {p} {s : ℕ} (F : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum (s+1)) (U : PhysicalT3PolynomialRaw ι)
    (out : Fin 4 → JetLeg × Pt) : MvPolynomial (Option ι) ℂ :=
  if h : d.external = 4 then
    physicalT3PolynomialPlaneVertex d.family [] (F.internal d.pairs) d.mask g.value U
      (Prod.fst ∘ out ∘ Fin.cast h) (Prod.snd ∘ out ∘ Fin.cast h)
  else 0

private theorem polynomialPlaneDatum_eval {ι : Type*}
    {p} {s : ℕ} (F : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum (s+1)) (U : PhysicalT3PolynomialRaw ι)
    (out : Fin 4 → JetLeg × Pt) (t : Option ι → ℂ) :
    MvPolynomial.eval t (physicalT3PolynomialPlaneDatum F g d U out) =
      F.fieldDatum g d (fun w k b y => MvPolynomial.eval t (U w k b y))
        [] 4 (Prod.fst ∘ out) (Prod.snd ∘ out) := by
  by_cases h : d.external = 4
  · have hcast {M : Type} {k : ℕ} (h : k = 4) (f : Fin 4 → M) :
        h.symm ▸ f = f ∘ Fin.cast h := by
      subst k
      rfl
    have heven (i : Fin (s+1)) : Even (d.family.words i).length := by
      rw [d.length]
      exact d.even i
    simp only [physicalT3PolynomialPlaneDatum, dite_eq_left h,
      PhysicalT3PlaneShellCutoff.fieldDatum, dite_eq_left h.symm, hcast h]
    exact physicalT3_polynomialPlaneVertex_eval d.family heven []
      (F.internal d.pairs) d.mask g.value U _ _ t
  · simp [physicalT3PolynomialPlaneDatum, PhysicalT3PlaneShellCutoff.fieldDatum, h, Ne.symm h]

/-- The tested polynomial on an original ordered quartet, including the
carry, canonical self and branching terms of the UV correction. -/
@[expose] noncomputable def physicalT3PolynomialPlaneQuartic {ι : Type*}
    {p} (F : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (U : PhysicalT3PolynomialRaw ι) (out : Fin 4 → JetLeg × Pt)
    (test : Fin 4 → JetLeg × Pt → ℂ) : MvPolynomial (Option ι) ℂ :=
  MvPolynomial.C (∏ i, test i (out i)) *
    ((U [] 4 (Prod.fst ∘ out) (Prod.snd ∘ out) +
      ∑ d : F.self, physicalT3PolynomialPlaneDatum F g d.val.datum U out) +
      ∑ d : F.branch, physicalT3PolynomialPlaneDatum F g d.val.2 U out)

/-- The polynomial evaluates against the original receiving tests at
the independently truncated prepared plane quartic. The tuple can be
pinned before this equality is applied. -/
theorem physicalT3_polynomialPlaneQuartic_eval {ι : Type*}
    {p} (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (F : PhysicalT3PlanePrefixCutoff) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData p) (U : PhysicalT3PolynomialRaw ι)
    (out : Fin 4 → JetLeg × Pt) (test : Fin 4 → JetLeg × Pt → ℂ) (t : Option ι → ℂ) :
    let H := fun k => (PhysicalT2BulkHistory.state A V k).1
    let outer := fun w k α x => MvPolynomial.eval t (U w k α x)
    MvPolynomial.eval t (physicalT3PolynomialPlaneQuartic F.correction g U out test) =
      (∏ i, test i (out i)) *
        physicalT3PlanePrepared (physicalKernelChart A false) F H l g outer 0 [] 4
          (Prod.fst ∘ out) (Prod.snd ∘ out) := by
  intro H outer
  rw [physicalT3_ordinaryPlanePrepared_zero_quartic_eq_outer_add_correction]
  simp only [physicalT3PolynomialPlaneQuartic, map_mul, MvPolynomial.eval_C,
    map_add, map_sum, polynomialPlaneDatum_eval, outer]

end TiltedIsing.Impl.RG.Packet3


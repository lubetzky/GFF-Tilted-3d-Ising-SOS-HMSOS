-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrderReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCanonicalMarks
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows
import Mathlib.Tactic

/-! # The canonical empty retained selection of the finite BBF polynomial -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

private theorem vacuumPlanarSpatial_emptyWedge {d n : ℕ} (hn : n = 0)
    (v : Fin n → GeneratorSpace d) : ExteriorAlgebra.ιMulti ℂ n v = 1 := by
  subst n
  exact ExteriorAlgebra.ιMulti_zero_apply v

/-- The empty retained choice in the finite BBF polynomial uses the very
same scalar cofactor as the native vacuum datum. The coordinate assignment
on the original slots is the inverse of its balanced Wick enumeration. -/
theorem vacuumPlanarSpatial_vacuumDatum_scalar
    {r m j : ℕ} {p : Fin 2 → ℝ × ℝ} (d : SourceRGVacuumColorDatum (r+1))
    (g : JetKernelOneStepPairingData p) (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Pt → Fin m) (v : JetLeg × Pt → GeneratorSpace j)
    (z : BulkVacuumOccurrences d) :
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let σ := firstTreeBalancedRoleEnum role d.balanced
    let occ := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)
    let coord := occ ∘ σ.symm
    (∀ i k : Fin q, C (b (z (Fin.castAdd q i))) (w (z (Fin.natAdd q k))) =
      g.value (z (Fin.castAdd q i)) (z (Fin.natAdd q k))) →
    grassmannScalarPart j (finiteVolumeBBFChoicePolynomial C
        (jetKernelOneStepInputFamily (fun i => d.degree i + 2))
        role d.balanced (b ∘ coord) (w ∘ coord) (v ∘ coord)) =
      gaussianMarkedTreeCoefficient d.family id id (renormalizedExternalVectors _)
        (jetKernelOneStepCovariance g.value z) (renormalizedExternalMonomial _) := by
  intro role q σ occ coord hC
  let n := firstTreeRoleCount role .external
  let bs (i : Fin q) := b (coord (σ (Fin.castAdd n (Fin.castAdd q i))))
  let ws (i : Fin q) := w (coord (σ (Fin.castAdd n (Fin.natAdd q i))))
  have hOcc (i : Fin (q+q)) : occ (Fin.castAdd n i) = z i := by
    exact Fin.append_left z _ i
  have hbs (i : Fin q) : bs i = b (z (Fin.castAdd q i)) := by
    simp only [bs, coord, Function.comp_apply, σ.symm_apply_apply, hOcc]
  have hws (i : Fin q) : ws i = w (z (Fin.natAdd q i)) := by
    simp only [ws, coord, Function.comp_apply, σ.symm_apply_apply, hOcc]
  let D := C.submatrix bs ws
  have hD : D = jetKernelOneStepCovariance g.value z := by
    ext i k
    exact ((congrArg₂ (fun i k => C i k) (hbs i) (hws k)).trans (hC i k))
  have hpoly :
      finiteVolumeBBFChoicePolynomial C
          (jetKernelOneStepInputFamily (fun i => d.degree i + 2))
          role d.balanced (b ∘ coord) (w ∘ coord) (v ∘ coord) =
        gaussianMarkedTreeCoefficient d.family id id (renormalizedExternalVectors n)
          D (renormalizedExternalMonomial n) • (1 : Algebra j) := by
    have hn : n = 0 := d.vacuum
    unfold finiteVolumeBBFChoicePolynomial
    dsimp only
    rw [vacuumPlanarSpatial_emptyWedge hn]
    rfl
  have hone : grassmannScalarPart j (1 : Algebra j) = 1 := by
    rw [grassmannScalarPart_eq_augmentation]
    exact map_one (ExteriorAlgebra.algebraMapInv : Algebra j →ₐ[ℂ] ℂ)
  rw [hpoly, map_smul, hone, smul_eq_mul, mul_one, hD]

/-- At a fixed canonical vacuum datum and occurrence assignment, the
Taylor coefficient of its finite BBF polynomial is exactly the sum of the
original restricted histories with all labelled allocations. This includes
the unary two-mark contact and leaves the signs of the BBF channels intact. -/
theorem vacuumPlanarSpatial_vacuumDatum_taylor_eq_rows
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {r m j : ℕ} {p : Fin 2 → ℝ × ℝ} (d : SourceRGVacuumColorDatum (r+1))
    (g : JetKernelOneStepPairingData p) (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Pt → Fin m) (v : JetLeg × Pt → GeneratorSpace j)
    (z : BulkVacuumOccurrences d) (W : Finset Pt)
    (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n a x, AnalyticAt ℂ (fun t => f t n a x) x₀) (e : SourceWord) :
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let σ := firstTreeBalancedRoleEnum role d.balanced
    let occ := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)
    let coord := occ ∘ σ.symm
    let polynomial := finiteVolumeBBFChoicePolynomial C
      (jetKernelOneStepInputFamily (fun i => d.degree i + 2))
      role d.balanced (b ∘ coord) (w ∘ coord) (v ∘ coord)
    let V (t : A) := ((r+1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family *
      jetKernelOneStepInputProduct d.family
        (sourceRGRawMaskedInput d.family d.mask
          (fun _ => vacuumPlanarSpatialRestrict W (fun _ => f t) [])) occ *
      grassmannScalarPart j polynomial
    (∀ i k : Fin q, C (b (z (Fin.castAdd q i))) (w (z (Fin.natAdd q k))) =
      g.value (z (Fin.castAdd q i)) (z (Fin.natAdd q k))) →
    (e.length.factorial : ℂ)⁻¹ *
      iteratedFDeriv ℂ e.length V x₀ (direction ∘ e.get) =
      ∑ o : Fin e.length → Fin (r+1), ∑ h : JetKernelOneStepWickHistories
          d.family.blackVertex d.family.whiteVertex,
        bulkVacuumBBFRow g
          (vacuumPlanarSpatialRestrict W (vacuumPlanarSpatialTaylorInput f direction x₀))
          e ⟨r,d,o,z,h⟩ := by
  classical
  intro role q σ occ coord polynomial V hC
  let H := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let D := jetKernelOneStepCovariance g.value z
  let channel (h : H) := renormalizedVertexBBFChannel d.family D h.1.val h.2.val
  have heven (i : Fin (r+1)) : Even (d.family.words i).length := d.length i ▸ d.even i
  have hPolynomial : grassmannScalarPart j polynomial = ∑ h, channel h := by
    calc
      _ = gaussianMarkedTreeCoefficient d.family id id (renormalizedExternalVectors _)
          D (renormalizedExternalMonomial _) :=
        vacuumPlanarSpatial_vacuumDatum_scalar d g C b w v z hC
      _ = _ := by
        rw [← renormalizedVertexCumulant_eq_forest _ heven, renormalizedVertexCumulant_eq_bbf _ heven]
        exact (sum_subtype_histories wickSpanningTrees
          (fun S => compatibleContractionHistories S.toList d.family.blackVertex d.family.whiteVertex)
          (renormalizedVertexBBFChannel d.family D)).symm
  let child (i : Fin (r+1)) (t : A) :=
    sourceRGRawMaskedInput d.family d.mask
      (fun _ => vacuumPlanarSpatialRestrict W (fun _ => f t) []) i
      (fun k => (occ ((d.family.words i).get k)).1)
      (fun k => (occ ((d.family.words i).get k)).2)
  let weight (t : A) := ((r+1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family *
    ∏ i, child i t
  let term (h : H) (t : A) := weight t * channel h
  have hEq : V = (fun t => ∑ h, term h t) := by
    funext t
    change weight t * grassmannScalarPart j polynomial = _
    rw [hPolynomial, Finset.mul_sum]
  have hChild (i : Fin (r+1)) : AnalyticAt ℂ (child i) x₀ := by
    dsimp only [child, sourceRGRawMaskedInput, vacuumPlanarSpatialRestrict]
    split_ifs
    · exact hf _ _ _
    · exact analyticAt_const
    · exact analyticAt_const
  have hProduct : AnalyticAt ℂ (fun t => ∏ i, child i t) x₀ :=
    Finset.univ.analyticAt_fun_prod (fun i _ => hChild i)
  let factor := ((r+1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family
  have hConstant : AnalyticAt ℂ (fun _ : A => factor) x₀ := analyticAt_const
  have hWeight : AnalyticAt ℂ weight x₀ := by
    change AnalyticAt ℂ (fun t => factor * ∏ i, child i t) x₀
    exact hConstant.mul hProduct
  have hTerm (h : H) : AnalyticAt ℂ (term h) x₀ :=
    hWeight.mul analyticAt_const
  rw [hEq, iteratedFDeriv_fun_sum_apply (fun h _ => (hTerm h).contDiffAt)]
  simp only [sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  exact vacuumPlanarSpatial_history_taylor_eq_allocated g W f x₀ direction hf e r d z h

end TiltedIsing.Impl.RG.Packet3


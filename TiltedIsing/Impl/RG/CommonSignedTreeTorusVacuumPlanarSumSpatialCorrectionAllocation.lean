-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCanonicalMarks
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionPolynomial
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCanonicalMarks
import Mathlib.Tactic

/-! # Labelled source allocation at a finite correction selection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The Taylor coefficient of the masked child product for a fixed
positive-degree correction selection uses exactly the original allocation.
The single global Taylor factorial and each child factorial are retained
before the exterior contraction. -/
theorem vacuumPlanarSpatial_correctionInputProduct_taylor_eq_allocated
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] {r : ℕ}
    (d : JetKernelOneStepColorDatum (r+1)) (V : Finset Pt)
    (e : SourceWord) (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n a x, AnalyticAt ℂ (fun t => f t n a x) x₀)
    (y : (i : Fin (r+1)) → Fin (d.family.words i).length → JetLeg × V) :
    let mask := fun (K : Fin (r+1) → Raw) =>
      sourceRGRawMaskedInput d.family d.mask K
    let product := fun (K : Fin (r+1) → Raw) =>
      ∏ i, mask K i (fun j => (y i j).1) (fun j => (y i j).2.val)
    (e.length.factorial : ℂ)⁻¹ *
      iteratedFDeriv ℂ e.length (fun t => product fun _ => f t) x₀
        (direction ∘ e.get) =
      allocate e (vacuumPlanarSpatialTaylorInput f direction x₀) product := by
  classical
  intro mask product
  let a (i : Fin (r+1)) (j : Fin (d.family.words i).length) := (y i j).1
  let x (i : Fin (r+1)) (j : Fin (d.family.words i).length) := (y i j).2.val
  let child (i : Fin (r+1)) (t : A) := mask (fun _ => f t) i (a i) (x i)
  have hchild (i : Fin (r+1)) : AnalyticAt ℂ (child i) x₀ := by
    dsimp only [child, mask, sourceRGRawMaskedInput]
    split_ifs
    · exact hf _ _ _
    · exact analyticAt_const
  have hallocated (owner : Fin e.length → Fin (r+1)) (i : Fin (r+1)) :
      sourceDirectionalDerivative (sourceAllocatedDirections owner (direction ∘ e.get) i)
          (child i) x₀ =
        ((subword e owner i).length.factorial : ℂ) *
          mask (fun j => vacuumPlanarSpatialTaylorInput f direction x₀
              (subword e owner j)) i (a i) (x i) := by
    have hfac : ((subword e owner i).length.factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    by_cases hm : d.mask i (a i)
    · simp only [vacuumPlanarSpatial_allocatedDirections_eq_map, child, mask,
        sourceRGRawMaskedInput, vacuumPlanarSpatialTaylorInput, hm, ite_true,
        ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
    · have hzero (l : List A) : sourceDirectionalDerivative l (fun _ : A => (0 : ℂ)) =
          fun _ => 0 := by
        induction l with
        | nil => rfl
        | cons v vs ih =>
          rw [sourceDirectionalDerivative, ih]
          funext t
          rw [fderiv_const_apply]
          rfl
      have hz : child i = fun _ => 0 := by
        funext t
        simp [child, mask, sourceRGRawMaskedInput, hm]
      rw [hz, hzero]
      simp [mask, sourceRGRawMaskedInput, hm]
  change (e.length.factorial : ℂ)⁻¹ *
    iteratedFDeriv ℂ e.length (fun t => ∏ i, child i t) x₀ (direction ∘ e.get) = _
  rw [iteratedFDeriv_prod_eq_sourceAllocations child hchild]
  simp only [allocate, hallocated, Finset.prod_mul_distrib, product, a, x]

/-- The Gaussian polynomial of one fixed positive-degree colour datum
on actual section jets has the corresponding restricted ordered exterior
coefficients. The matrix uses precisely the spatial pairing entries of
that datum. -/
theorem vacuumPlanarSpatial_correctionSection_colorPolynomial
    {r m d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (a : JetKernelOneStepColorDatum (r+1)) (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (K : Fin (r+1) → Raw)
    (ix : Fin m ≃ JetLeg × V) (v : JetLeg × V → Grassmann.GeneratorSpace d) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1,(ix i).2.val) ((ix j).1,(ix j).2.val)
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    let c := (∏ i, (((a.family.words i).length.factorial : ℕ) : ℂ))⁻¹
    let input := sourceRGRawMaskedInput a.family a.mask K
    let restricted := fun i => vacuumPlanarSpatialRestrict V (fun _ => K i) []
    c • (∑ y : (i : Fin (r+1)) → Fin (a.degree i + 2) → JetLeg × V,
      let coord := fun k => y (slot.symm k).1 (slot.symm k).2
      (∏ i, input i (fun j => (y i (Fin.cast (a.length i) j)).1)
          (fun j => (y i (Fin.cast (a.length i) j)).2.val)) •
        finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
          role a.balanced (ix.symm ∘ coord) (ix.symm ∘ coord) (v ∘ coord)) =
      (a.external.factorial : ℂ)⁻¹ •
        (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → V,
          sourceRGRawColorContraction g (r+1) a restricted a.external α (Subtype.val ∘ x) •
            ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j))) := by
  intro C
  exact vacuumPlanarSpatial_colorContraction_polynomial a g V K C ix.symm ix.symm v
    (fun l z => by simp only [C, Equiv.apply_symm_apply])

end TiltedIsing.Impl.RG.Packet3


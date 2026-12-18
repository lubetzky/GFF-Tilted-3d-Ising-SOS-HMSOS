-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Tactic

/-! # Marked Taylor coefficients of the original canonical vacuum histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- Taylor coefficients in the ordered source convention, for the finite
spatial input read in any ambient source coordinates. -/
@[expose] noncomputable def vacuumPlanarSpatialTaylorInput
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (f : A → Raw) (direction : CoefficientRgEdge → A) (x₀ : A) : SourceWord → Raw :=
  fun w n a z => (w.length.factorial : ℂ)⁻¹ *
    sourceDirectionalDerivative (w.map direction) (fun t => f t n a z) x₀

private theorem vacuumPlanarSpatial_allocatedDirections_eq_map
    {A : Type*} {r : ℕ} (e : SourceWord) (owner : Fin e.length → Fin r)
    (direction : CoefficientRgEdge → A) (i : Fin r) :
    sourceAllocatedDirections owner (direction ∘ e.get) i = (subword e owner i).map direction := by
  classical
  simp only [sourceAllocatedDirections, subword, List.ofFn_eq_map, List.filterMap_map,
    List.map_filterMap]
  congr 1
  funext j
  by_cases h : owner j = i <;> simp [h]

/-- The Taylor coefficient of a complete, spatially restricted, canonical
history is exactly its allocated rows. In particular when the arity is one
the unique allocation keeps both marks on the child with the global (1/2!)
and its compensating child factorial. -/
theorem vacuumPlanarSpatial_history_taylor_eq_allocated
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (W : Finset Pt)
    (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n a x, AnalyticAt ℂ (fun t => f t n a x) x₀)
    (e : SourceWord) (r : ℕ) (d : SourceRGVacuumColorDatum (r+1))
    (z : BulkVacuumOccurrences d)
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :
    let occ := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)
    let v (t : A) :=
      ((r+1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family *
        jetKernelOneStepInputProduct d.family
          (sourceRGRawMaskedInput d.family d.mask
            (fun _ => vacuumPlanarSpatialRestrict W (fun _ => f t) [])) occ *
        renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance g.value z) h.1.val h.2.val
    (e.length.factorial : ℂ)⁻¹ *
      iteratedFDeriv ℂ e.length v x₀ (direction ∘ e.get) =
      ∑ owner : Fin e.length → Fin (r+1), bulkVacuumBBFRow g
        (vacuumPlanarSpatialRestrict W (vacuumPlanarSpatialTaylorInput f direction x₀))
        e ⟨r,d,owner,z,h⟩ := by
  classical
  intro occ v
  let a (i : Fin (r+1)) (j : Fin (d.family.words i).length) :=
    (occ ((d.family.words i).get j)).1
  let x (i : Fin (r+1)) (j : Fin (d.family.words i).length) :=
    (occ ((d.family.words i).get j)).2
  let child (i : Fin (r+1)) (t : A) :=
    sourceRGRawMaskedInput d.family d.mask
      (fun _ => vacuumPlanarSpatialRestrict W (fun _ => f t) []) i (a i) (x i)
  let channel := renormalizedVertexBBFChannel d.family
    (jetKernelOneStepCovariance g.value z) h.1.val h.2.val
  let scale := ((r+1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family * channel
  have hv : v = fun t => scale • ∏ i, child i t := by
    funext t
    change _ * (∏ i, child i t) * channel = _
    simp only [smul_eq_mul, scale]
    ring
  have hchild (i : Fin (r+1)) : AnalyticAt ℂ (child i) x₀ := by
    dsimp only [child, sourceRGRawMaskedInput, vacuumPlanarSpatialRestrict]
    split_ifs
    · exact hf _ _ _
    · exact analyticAt_const
    · exact analyticAt_const
  have hallocated (owner : Fin e.length → Fin (r+1)) (i : Fin (r+1)) :
      sourceDirectionalDerivative (sourceAllocatedDirections owner (direction ∘ e.get) i)
          (child i) x₀ =
        ((subword e owner i).length.factorial : ℂ) *
          sourceRGRawMaskedInput d.family d.mask
            (fun j => vacuumPlanarSpatialRestrict W (vacuumPlanarSpatialTaylorInput f direction x₀)
              (subword e owner j)) i (a i) (x i) := by
    have hfac : ((subword e owner i).length.factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    by_cases hm : d.mask i (a i) <;> by_cases hx : ∀ j, x i j ∈ W
    · simp only [vacuumPlanarSpatial_allocatedDirections_eq_map, child, sourceRGRawMaskedInput,
        vacuumPlanarSpatialRestrict, vacuumPlanarSpatialTaylorInput, hm, hx, implies_true, ite_true,
        ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
    all_goals
      have hzero (l : List A) : sourceDirectionalDerivative l (fun _ : A => (0 : ℂ)) =
          fun _ => 0 := by
        induction l with
        | nil => rfl
        | cons v vs ih =>
          rw [sourceDirectionalDerivative, ih]
          funext t
          rw [fderiv_const_apply]
          rfl
      have hcz : child i = fun _ => 0 := by
        funext t
        simp [child, sourceRGRawMaskedInput, vacuumPlanarSpatialRestrict, hm, hx]
      rw [hcz, hzero]
      simp [sourceRGRawMaskedInput, vacuumPlanarSpatialRestrict, hm, hx]
  rw [hv, iteratedFDeriv_const_smul_apply'
    (Finset.univ.analyticAt_fun_prod (fun i _ => hchild i)).contDiffAt]
  simp only [smul_apply, smul_eq_mul]
  rw [iteratedFDeriv_prod_eq_sourceAllocations _ hchild]
  simp only [hallocated, Finset.mul_sum, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro owner _
  simp only [bulkVacuumBBFRow, jetKernelOneStepInputProduct, scale, occ, a, x, channel]
  ring

/-- At connected order one the native Taylor coefficient of the same
analytic child is precisely the canonical unary two-mark contact. The
two directions may coincide. -/
theorem vacuumPlanarSpatial_unaryTwo_taylor_eq_contact
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (W : Finset Pt)
    (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n a x, AnalyticAt ℂ (fun t => f t n a x) x₀)
    (e₀ e₁ : CoefficientRgEdge) (d : SourceRGVacuumColorDatum 1)
    (z : BulkVacuumOccurrences d)
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :
    let e : SourceWord := [e₀, e₁]
    let occ := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)
    let v (t : A) :=
      jetKernelOneStepDatumNormalization d.family *
        jetKernelOneStepInputProduct d.family
          (sourceRGRawMaskedInput d.family d.mask
            (fun _ => vacuumPlanarSpatialRestrict W (fun _ => f t) [])) occ *
        renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance g.value z) h.1.val h.2.val
    (2 : ℂ)⁻¹ * iteratedFDeriv ℂ e.length v x₀ (direction ∘ e.get) =
      bulkVacuumBBFRow g
        (vacuumPlanarSpatialRestrict W (vacuumPlanarSpatialTaylorInput f direction x₀))
        e ⟨0,d,fun _ => 0,z,h⟩ := by
  intro e occ v
  have hc := vacuumPlanarSpatial_history_taylor_eq_allocated g W f x₀ direction hf e 0 d z h
  have howner (owner : Fin e.length → Fin 1) : owner = fun _ => 0 := Subsingleton.elim _ _
  have hsum (a : (Fin e.length → Fin 1) → ℂ) :
      (∑ o, a o) = a (fun _ => 0) := by
    classical
    rw [Finset.sum_eq_single (fun _ => 0)]
    · intro o _ ho
      exact (ho (howner o)).elim
    · simp
  have he : e.length.factorial = 2 := rfl
  have hfac : (0 + 1).factorial = 1 := rfl
  simpa only [hsum, he, hfac, occ, v, Nat.cast_one, Nat.cast_two, inv_one, one_mul] using hc

end TiltedIsing.Impl.RG.Packet3


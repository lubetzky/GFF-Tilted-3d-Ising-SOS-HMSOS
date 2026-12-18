-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SiteKinetic
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PreparedSiteSlots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialVacuumProjection

/-! # Forward preparation of a finite sum of native ordered site words -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The receiving quotient word keeps the charge and flavour of each
emitted slot in its original order. Its jet multiplier has already
entered the receiving-slot coefficient. -/
@[expose] def physicalT3PreparedReceivingWord {T : RGTorusShape} {d : ℕ}
    (l : Fin d → JetLeg × Q[T]) (y : Fin d → Q[T]) : Fin d → JetLeg × Q[T] :=
  fun i => (((l i).1.1, JetMultiIndex.zero), y i)

/-- The projector and field conversion act on an inherited word by
independent site substitutions. The same emitted slot is the input
of its substitution in every receiving assignment. -/
theorem physicalT3PrepareSiteWord_eq_receivingSum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (z : ℂ) {d : ℕ} (l : Fin d → JetLeg × Q[T]) :
    let S := ExteriorAlgebra.map (physicalT3PreparationFieldMap G k z)
    let P := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) k)
    S (P (ExteriorAlgebra.ιMulti ℂ d (physicalT3SiteGenerator G A ∘ l))) =
      ∑ y : Fin d → Q[T], (∏ i, physicalT3PreparedSiteSlot G A k z (l i) (y i)) •
        ExteriorAlgebra.ιMulti ℂ d
          (physicalT3SiteGenerator G A ∘ physicalT3PreparedReceivingWord l y) := by
  intro S P
  let W := (ExteriorAlgebra.ιMulti ℂ d (M := GeneratorSpace G.modes)).toMultilinearMap
  simp only [S, P, ExteriorAlgebra.map_apply_ιMulti, Function.comp_def,
    physicalT3PreparedSiteSlot_sum]
  change W (fun i => ∑ y : Q[T], physicalT3PreparedSiteSlot G A k z (l i) y •
    physicalT3SiteGenerator G A (((l i).1.1, JetMultiIndex.zero), y)) = _
  rw [W.map_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact W.map_smul_univ _ _

private theorem wedge_eq_one_of_degree_zero {n d : ℕ} (hd : d = 0)
    (v : Fin d → GeneratorSpace n) : ExteriorAlgebra.ιMulti ℂ d v = 1 := by
  subst d
  exact ExteriorAlgebra.ιMulti_zero_apply _

/-- The affine preparation of the finite ordered site polynomial is
a sum over the inherited atom and its receiving assignments plus the
kinetic insertion. Removing the vacuum removes exactly the degree-zero
atoms. The inherited projector and the single conversion are explicit. -/
theorem physicalT3PrepareSitePolynomial_eq_receivingSum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (z : ℂ) {J : Type*} [Fintype J]
    (degree : J → ℕ) (l : (j : J) → Fin (degree j) → JetLeg × Q[T])
    (c : J → ℂ) (K : Matrix (Fin G.modes) (Fin G.modes) ℂ) :
    let S := ExteriorAlgebra.map (physicalT3PreparationFieldMap G k z)
    let P := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) k)
    let L := P (∑ j : J, c j • ExteriorAlgebra.ιMulti ℂ (degree j)
      (physicalT3SiteGenerator G A ∘ l j))
    let s : ℂ := if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))
    S (L - grassmannScalarPart G.modes L • 1 + bilinearForm G.modes K) =
      (∑ j : J, if degree j = 0 then 0 else
        ∑ y : Fin (degree j) → Q[T],
          (c j * ∏ i, physicalT3PreparedSiteSlot G A k z (l j i) (y i)) •
            ExteriorAlgebra.ιMulti ℂ (degree j)
              (physicalT3SiteGenerator G A ∘ physicalT3PreparedReceivingWord (l j) y)) +
        ∑ b, ∑ w, ∑ y : Fin 2 → Q[T],
          ((s ^ 2 * K b w) * ∏ i,
            physicalT3AssignedSlotSiteCoefficient G (physicalT3KineticModeWord b w i) (y i)) •
            ExteriorAlgebra.ιMulti ℂ 2
              (physicalT3SiteGenerator G A ∘ physicalT3KineticSiteWord G b w y) := by
  intro S P L s
  have hkin := physicalT3PreparationFieldMap_bilinear_eq_siteWordSum G A k z K
  let V (j : J) := ExteriorAlgebra.ιMulti ℂ (degree j)
    (G.projection (physicalNativeShellChart A) k ∘ (physicalT3SiteGenerator G A ∘ l j))
  have hV : L = ∑ j, c j • V j := by
    simp only [L, P, V, map_sum, map_smul, ExteriorAlgebra.map_apply_ιMulti]
  rw [map_add, show S (bilinearForm G.modes K) = _ from hkin, hV, map_sum,
    Finset.sum_smul, ← Finset.sum_sub_distrib, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : degree j = 0
  · have hv : V j = 1 := wedge_eq_one_of_degree_zero hj _
    rw [hv, map_smul, grassmannScalarPart_eq_augmentation, AlgHom.toLinearMap_apply, map_one,
      smul_eq_mul, mul_one, sub_self, map_zero, ite_eq_left hj]
  · have hv := vacuumPlanarSpatial_scalarPart_wedge_eq_zero (Nat.pos_of_ne_zero hj)
      (G.projection (physicalNativeShellChart A) k ∘ (physicalT3SiteGenerator G A ∘ l j))
    change grassmannScalarPart G.modes (V j) = 0 at hv
    rw [map_smul, hv, smul_zero, zero_smul, sub_zero, map_smul, ite_eq_right hj]
    have hprep := physicalT3PrepareSiteWord_eq_receivingSum G A k z (l j)
    simp only [ExteriorAlgebra.map_apply_ιMulti] at hprep
    simp only [S, V, ExteriorAlgebra.map_apply_ιMulti]
    rw [hprep, Finset.smul_sum]
    simp only [smul_smul]

end TiltedIsing.Impl.RG.Packet3


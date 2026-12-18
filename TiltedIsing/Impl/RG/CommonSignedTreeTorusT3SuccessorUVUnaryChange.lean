-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVResidualChange
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterAllocatedSiteMass
import TiltedIsing.Impl.RG.TorusFirstStepImageForest
import Mathlib.Tactic

/-! # The contracted UV factor on the order-one native history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

private theorem outerBBFProduct_unary
    {q : ℕ} (tree : Finset (ForestPair (Fin 1))) (ht : tree ∈ wickSpanningTrees)
    (b w : Fin q → Fin 1) (hist : ContractionHistory q tree.toList.length)
    (sgn amp : ℂ) (C : Matrix (Fin q) (Fin q) ℂ) :
    outerBBFProduct tree b w hist sgn (fun _ : Fin 1 => amp) C =
      (sgn * amp) * outerResidualIntegral tree b w hist C := by
  have hc := wickSpanningTrees_card ht
  simp only [Fintype.card_fin] at hc
  have hlen : tree.toList.length = 0 := by rw [Finset.length_toList]; omega
  have hp : contractionCovarianceProduct C hist = 1 := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    have empty : IsEmpty (Fin tree.toList.length) := by rw [hlen]; infer_instance
    exact Finset.prod_of_isEmpty _
  rw [outerBBFProduct, hp, mul_one, Fin.prod_univ_one]

private theorem sourceDirectionalDerivative_empty_allocation
    {E : Finset CoefficientRgEdge} (F : CoefficientRgFiniteSource E → ℂ) :
    sourceDirectionalDerivative
      (sourceAllocatedDirections (Fin.elim0 : Fin 0 → Fin 1)
        (fun i => Pi.single (Fin.elim0 i : E) 1) 0) F 0 = F 0 := by
  simp only [sourceAllocatedDirections, List.ofFn_zero, List.filterMap_nil, sourceDirectionalDerivative]

/-- With one original primitive, all covariance dependence in the
allocated BBF factor belongs to its grouped residual. This is valid for
every emitted degree and every original balanced choice. -/
theorem physicalT3_uvUnaryBBFFactor_eq_residual
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} {n : ℕ} (h : PhysicalTorusOuterHistory J[T,E] 1 n)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ) :
    let word := physicalTorusOuterWords h.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun i => (label i).2 != 0) h.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role h.2.1.property)
    let l := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let m := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let hist := h.2.2.2.1.val
    let prefactor := (f.wickSign * (contractionHistorySign hist : ℂ)) *
      physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E 0) (h.1 0)
    physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C (Fin.elim0 : Fin 0 → E) h Fin.elim0 =
      prefactor * outerResidualIntegral h.2.2.1.val f.blackVertex f.whiteVertex hist (C.submatrix l m) := by
  intro word label role f l m hist prefactor
  let sg := f.wickSign * (contractionHistorySign hist : ℂ)
  let F (i : Fin 1) := fun X => physicalTorusOuterAmplitude D β ξ hT cut y
    (torusFirstStepProjectSources T E X) (h.1 i)
  let alloc (i : Fin 1) := sourceDirectionalDerivative
    (sourceAllocatedDirections (Fin.elim0 : Fin 0 → Fin 1)
      (fun u => Pi.single (Fin.elim0 u : E) 1) i) (F i) 0
  have ha : alloc = (fun _ : Fin 1 => F 0 0) := by
    funext i
    rw [Subsingleton.elim i 0]
    exact sourceDirectionalDerivative_empty_allocation (F 0)
  have hs : ((Nat.factorial 0 : ℂ)⁻¹ * (Nat.factorial 1 : ℂ)⁻¹ * f.wickSign *
      (contractionHistorySign hist : ℂ)) = sg := by
    simp only [sg, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  calc
    _ = outerBBFProduct h.2.2.1.val f.blackVertex f.whiteVertex hist
        ((Nat.factorial 0 : ℂ)⁻¹ * (Nat.factorial 1 : ℂ)⁻¹ * f.wickSign *
          (contractionHistorySign hist : ℂ)) alloc (C.submatrix l m) := by
      rfl
    _ = _ := by
      rw [hs, ha]
      exact outerBBFProduct_unary h.2.2.1.val h.2.2.1.property f.blackVertex f.whiteVertex hist
        sg (F 0 0) (C.submatrix l m)

/-- On the original empty-word unary history, change only the
contracted absorbed covariance. The principal matrix is formed on the
same lifted slots, and the original endpoint amplitude is paid once. -/
theorem physicalT3_uvUnaryBBF_change_le_of_periodization
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} (h : PhysicalTorusOuterHistory J[T,E] 1 G.modes)
    {g η : ℝ} (hg : 0 < g) (hη : 0 ≤ η) :
    let word := physicalTorusOuterWords h.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun i => (label i).2 != 0) h.2.1.val
    let l := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let m := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let hist := h.2.2.2.1.val
    let n := firstTreeRoleCount role .fastBlack - h.2.2.1.val.toList.length
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let lift i := o (rgBerezinCoordinateIndex T i)
    let P : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ :=
      fun a k => physicalVacuumNativeSiteImage S O 0 (lift a) (lift k) 0
    let mass (t : HexCoord) := firstIntegrationSpatialWeight η t *
      ‖physicalVacuumNativeLatticeRow S.family S.member O 0 t‖
    (Fintype.card X[T] : ℝ)⁻¹ *
        (∑ χ : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
          ‖physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
            (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ g →
    Summable mass → (∑' t, mass t) ≤ g →
    (∀ a k, HasSum (physicalVacuumNativeSiteImage S O 0 (lift (l a)) (lift (m k))) (C (l a) (m k))) →
    (∀ a k : Fin n,
      let diff := torusFirstStepModeCoordinates (lift (l (contractionResidualBlack hist a))) -
        torusFirstStepModeCoordinates (lift (m (contractionResidualWhite hist k)))
      momentumNorm (diff.1, diff.2) ≤ vacuumTreeSystole T / 4) →
    let B := physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C (Fin.elim0 : Fin 0 → E) h Fin.elim0
    let B₀ := physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist P (Fin.elim0 : Fin 0 → E) h Fin.elim0
    ‖B - B₀‖ ≤ Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
      (‖physicalTorusOuterAmplitude D β ξ hT cut G.twist (torusFirstStepProjectSources T E 0) (h.1 0)‖ *
        ((n : ℝ)^2 * Real.sqrt 2 ^ n * g ^ (n - 1) * ∑' t, mass t)) := by
  intro word label role l m hist n C lift P mass hSpec hf hMass hC hshort B B₀
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role h.2.1.property)
  let prefactor := (f.wickSign * (contractionHistorySign hist : ℂ)) *
    physicalTorusOuterAmplitude D β ξ hT cut G.twist (torusFirstStepProjectSources T E 0) (h.1 0)
  have hb : B = prefactor * outerResidualIntegral h.2.2.1.val f.blackVertex f.whiteVertex hist
      (C.submatrix l m) := physicalT3_uvUnaryBBFFactor_eq_residual D β ξ hT cut G.twist h C
  have hb₀ : B₀ = prefactor * outerResidualIntegral h.2.2.1.val f.blackVertex f.whiteVertex hist
      (P.submatrix l m) := physicalT3_uvUnaryBBFFactor_eq_residual D β ξ hT cut G.twist h P
  have hrBound := physicalT3_uvResidual_change_le_of_periodization G S O w d hd hangle
    hchart hscale hO hinside cut hcut hsep r hr 0 h.2.2.1.val h.2.2.1.property
    f.blackVertex f.whiteVertex hist l m (lift ∘ l) (lift ∘ m) hg hη hSpec hf hMass hC hshort
  rw [hb, hb₀, ← mul_sub, norm_mul]
  have hp : ‖prefactor‖ =
      ‖physicalTorusOuterAmplitude D β ξ hT cut G.twist (torusFirstStepProjectSources T E 0) (h.1 0)‖ := by
    obtain ⟨s, hs⟩ := f.wickSign_is_unit_sign
    simp only [prefactor, hs, norm_mul, firstTree_unitSign_norm, one_mul]
  rw [hp, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hrBound (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3

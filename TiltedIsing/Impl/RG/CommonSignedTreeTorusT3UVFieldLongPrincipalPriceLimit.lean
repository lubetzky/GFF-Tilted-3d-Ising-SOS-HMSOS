-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalInverseLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionKernelReadback
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalAllocatedPrice
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionForestTaylor
import Mathlib.Tactic

/-! # Passing the principal BBF prices to the finite inverse -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Grassmann Transfer PhysicalT3Successor
open scoped Classical ENNReal Matrix Topology

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The signed residual integral has a continuous dependence on the finite covariance. -/
theorem uvPrincipal_outerResidualIntegral_continuous
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → V) (hist : ContractionHistory q S.toList.length) :
    Continuous (outerResidualIntegral S b w hist) := by
  rw [show outerResidualIntegral S b w hist = fun C =>
    ∑ σ : Equiv.Perm (Fin (q - S.toList.length)),
      ((σ.sign : ℂ) * uvResidualPermutationIntegral S b w hist σ) *
        ∏ j, C (contractionResidualBlack hist (σ j)) (contractionResidualWhite hist j)
    from funext (outerResidualIntegral_eq_sum_permutationIntegrals S b w hist hS)]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  exact continuous_finsetProd _ fun j _ => continuous_id.matrix_elem _ _

/-- The residual determinant and the original endpoint patch determinants
keep the same price on taking a pointwise finite-matrix limit. -/
theorem uvPrincipalAllocatedPatchPrice_of_tendsto
    {T : RGTorusShape} {E : Finset CoefficientRgEdge} {k : ℕ}
    {C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ}
    {F : ℕ → Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ}
    (hF : Tendsto F atTop (𝓝 C))
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (η M : ℝ)
    (h : PhysicalTorusOuterHistory J[T,E] (k+1) 1)
    (hp : ∀ N, uvPrincipalAllocatedPatchPrice (F N) chart w y η M h) :
    uvPrincipalAllocatedPatchPrice C chart w y η M h := by
  unfold uvPrincipalAllocatedPatchPrice at hp ⊢
  dsimp only at hp ⊢
  intro tag
  let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.1)
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
  let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
  let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
  let relabel := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords h.1))
    (firstTreeBalancedRoleEnum role h.2.1.property)
  let residual (A : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ) :=
    outerResidualIntegral h.2.2.1.val relabel.blackVertex relabel.whiteVertex h.2.2.2.1.val
      (A.submatrix b v)
  have hres : Continuous residual :=
    (uvPrincipal_outerResidualIntegral_continuous _ h.2.2.1.property _ _ _).comp
      (continuous_matrix fun i j => continuous_id.matrix_elem (b i) (v j))
  let det := ∏ i, ‖((chart (h.1 i) (tag i)).patchMatrix w y).det‖
  have hlim := (((hres.norm.mul (continuous_const (y := det))).tendsto C).comp hF)
  exact le_of_tendsto hlim (Eventually.of_forall fun N => hp N tag)

/-- The bound on the two orientations of the weighted support line
passes to the limit with the same constant. -/
theorem uvPrincipalSelectedSupportLine_of_tendsto
    {T : RGTorusShape} {a L : ℝ} (hL : 0 ≤ L)
    {C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ}
    {F : ℕ → Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ}
    (hF : Tendsto F atTop (𝓝 C))
    (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (hl : ∀ N, (∑' z, vacuumTorusSelectedSupportLine T a (F N) x z) ≤ ENNReal.ofReal L) :
    (∑' z, vacuumTorusSelectedSupportLine T a C x z) ≤ ENNReal.ofReal L := by
  classical
  let row (A : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ) :=
    ∑ z : QuotientHexVertex (rgPeriodLattice T.basis),
      (vacuumTorusSelectedLineMass T a A x.1 z.1 +
       vacuumTorusSelectedLineMass T a A z.1 x.1)
  have hrow A : (∑' z, vacuumTorusSelectedSupportLine T a A x z) = ENNReal.ofReal (row A) := by
    rw [tsum_fintype]
    unfold vacuumTorusSelectedSupportLine row
    symm
    apply ENNReal.ofReal_sum_of_nonneg
    intro z _
    unfold vacuumTorusSelectedLineMass
    dsimp only
    exact add_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  have hcont : Continuous row := by
    unfold row vacuumTorusSelectedLineMass
    refine continuous_finsetSum _ fun z _ => ?_
    exact (continuous_const.mul (continuous_id.matrix_elem _ _).norm).add
      (continuous_const.mul (continuous_id.matrix_elem _ _).norm)
  rw [hrow, ENNReal.ofReal_le_ofReal_iff hL]
  exact le_of_tendsto ((hcont.tendsto C).comp hF) (Eventually.of_forall fun N =>
    (ENNReal.ofReal_le_ofReal_iff hL).mp ((hrow (F N)).symm ▸ hl N))

/-- Entrywise evaluations of the section jets at parameter one converge to
the matched site matrix of the actual finite inverse. -/
theorem uvPrincipalSectionJet_tendsto_finiteInverse
    {T : RGTorusShape} {n m : ℕ} (y : Fin 3 → ℂ) (o : X[T] → HexCoord)
    (loc : HexVertex → Fin n) (fast : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin m) ℂ) (C J : Matrix (Fin m) (Fin m) ℂ)
    (W : Matrix (Fin m) (Fin n) ℂ)
    (hInv : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range (N+1), (-(J.transpose*C))^r)
      atTop (𝓝 (1 + J.transpose*C)⁻¹)) :
    let coeff q := Matrix.of fun a b =>
      (if q = 0 then fast a b else 0) +
        ∑ d, ∑ f, B a d * (C * (-(J.transpose * C))^q) d f * W f b
    let CP N := Matrix.of fun i j => (uvCompensatorJet N fun q =>
      physicalT3MatchedSiteCovariance y o loc (coeff q) i j).eval 1
    Tendsto CP atTop (𝓝 (physicalT3MatchedSiteCovariance y o loc
      (fast + B * (C * (1 + J.transpose * C)⁻¹) * W))) := by
  intro coeff CP
  let G := fun X : Matrix (Fin m) (Fin m) ℂ =>
    physicalT3MatchedSiteCovariance y o loc (fast + B * (C * X) * W)
  have hG : Continuous G := by
    have hsite : Continuous (fun X : Matrix (Fin m) (Fin m) ℂ => fast + B * (C * X) * W) :=
      continuous_const.add ((continuous_const.matrix_mul
        (continuous_const.matrix_mul continuous_id)).matrix_mul continuous_const)
    refine continuous_matrix fun i j => ?_
    exact (continuous_const.mul (hsite.matrix_elem _ _)).mul continuous_const
  have hjet N : CP N = G (∑ r ∈ Finset.range (N+1), (-(J.transpose*C))^r) := by
    ext i j
    simpa only [CP, G, coeff, Matrix.of_apply, one_pow, one_smul] using
      uvPrincipalSectionJet_eval_eq_finiteKernel y o loc fast B C J W N 1 i j
  rw [show CP = _ from funext hjet]
  exact (hG.tendsto _).comp hInv

end TiltedIsing.Impl.RG.Packet3

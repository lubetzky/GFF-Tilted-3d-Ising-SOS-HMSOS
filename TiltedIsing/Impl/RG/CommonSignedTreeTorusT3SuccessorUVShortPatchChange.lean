-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVUnaryChange
import Mathlib.Tactic

/-! # The projected patch in the empty-word unary UV comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- Use the original residual order on both sides of the short comparison.
The patch multiplier is attached to the mixed cofactor, so the bound
applies to any retained set of marked pairs and to its complement. -/
theorem physicalT3_shortResidualPatch_mass_le_of_cofactorCaps
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (tree : Finset (ForestPair V)) (htree : tree ∈ wickSpanningTrees)
    (b w : Fin q → V) (hist : ContractionHistory q tree.toList.length)
    (C : Matrix (Fin q) (Fin q) ℂ) (x z : Fin q → HexCoord)
    {η detMass cap : ℝ} (hη : 0 ≤ η) (hdet : 0 ≤ detMass) (hcap : 0 ≤ cap) :
    let d := q - tree.toList.length
    let P : Matrix (Fin q) (Fin q) ℂ := fun i k => physicalVacuumNativeSiteImage S O j (x i) (z k) 0
    let mass (t : HexCoord) := firstIntegrationSpatialWeight η t *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j t‖
    let row (a : Fin d × Fin d) :=
      (C (contractionResidualBlack hist a.1) (contractionResidualWhite hist a.2) -
        P (contractionResidualBlack hist a.1) (contractionResidualWhite hist a.2)) *
        shellResidualMarkedColumn tree b w hist C P a.2 (Pi.single a.1 1)
    Summable mass →
    (∀ i k : Fin d, HasSum (physicalVacuumNativeSiteImage S O j (x (contractionResidualBlack hist i))
      (z (contractionResidualWhite hist k))) (C (contractionResidualBlack hist i)
        (contractionResidualWhite hist k))) →
    (∀ i k : Fin d,
      let t := torusFirstStepModeCoordinates (x (contractionResidualBlack hist i)) -
        torusFirstStepModeCoordinates (z (contractionResidualWhite hist k))
      momentumNorm (t.1, t.2) ≤ vacuumTreeSystole T / 4) →
    (∀ i k : Fin d, ‖shellResidualMarkedColumn tree b w hist C P k (Pi.single i 1)‖ * detMass ≤ cap) →
    (∑ a, row a) = outerResidualIntegral tree b w hist C - outerResidualIntegral tree b w hist P ∧
    ∀ W : Finset (Fin d × Fin d), (∑ a ∈ W, ‖row a‖ * detMass) ≤
      Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
        ((d : ℝ)^2 * cap * ∑' t, mass t) := by
  classical
  intro d P mass row hmass himage hshort hcofactor
  constructor
  · unfold outerResidualIntegral
    rw [wickResidualIntegral_sub_eq_sum_columnIntegrals tree htree, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ =>
      (shellResidualColumnIntegral_eq_sum_entries tree htree b w hist C P k).symm
  · intro W
    let Δ := Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4))
    let M := ∑' t, mass t
    have hM : 0 ≤ M := tsum_nonneg fun t => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    have hΔ : 0 ≤ Δ := Real.exp_nonneg _
    have hrow (a : Fin d × Fin d) : ‖row a‖ * detMass ≤ Δ * M * cap := by
      have hentry := physicalVacuumNativeSite_sub_principal_le_of_quarterSystole S O j
        (x (contractionResidualBlack hist a.1)) (z (contractionResidualWhite hist a.2))
        (C (contractionResidualBlack hist a.1) (contractionResidualWhite hist a.2))
        hη (hshort a.1 a.2) hmass (himage a.1 a.2)
      dsimp only [row]
      rw [norm_mul, mul_assoc]
      exact mul_le_mul hentry (hcofactor a.1 a.2) (mul_nonneg (norm_nonneg _) hdet) (mul_nonneg hΔ hM)
    have hW : W.card ≤ d ^ 2 := by
      simpa [pow_two] using Finset.card_le_univ W
    calc
      _ ≤ ∑ _a ∈ W, Δ * M * cap := Finset.sum_le_sum fun a _ => hrow a
      _ = (W.card : ℝ) * (Δ * M * cap) := by simp
      _ ≤ (d : ℝ)^2 * (Δ * M * cap) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (mul_nonneg (mul_nonneg hΔ hM) hcap)
      _ = _ := by change _ = Δ * ((d : ℝ)^2 * cap * M); ring

/-- The first-shell short lower change uses the signed, unprojected
unary amplitude. A complete-patch cofactor estimate can price its
mixed residual before any outgoing site or upper receiving sum. -/
theorem physicalT3_uvUnaryBBF_patchChange_le_of_cofactorCaps
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} (h : PhysicalTorusOuterHistory J[T,E] 1 G.modes)
    {η detMass cap : ℝ} (hη : 0 ≤ η) (hdet : 0 ≤ detMass) (hcap : 0 ≤ cap) :
    let word := physicalTorusOuterWords h.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun i => (label i).2 != 0) h.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role h.2.1.property)
    let l := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let m := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let tree := h.2.2.1.val
    let hist := h.2.2.2.1.val
    let n := firstTreeRoleCount role .fastBlack - tree.toList.length
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let lift i := o (rgBerezinCoordinateIndex T i)
    let P : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ :=
      fun a k => physicalVacuumNativeSiteImage S O 0 (lift a) (lift k) 0
    let mass (t : HexCoord) := firstIntegrationSpatialWeight η t *
      ‖physicalVacuumNativeLatticeRow S.family S.member O 0 t‖
    Summable mass →
    (∀ a k, HasSum (physicalVacuumNativeSiteImage S O 0 (lift (l a)) (lift (m k))) (C (l a) (m k))) →
    (∀ a k : Fin n,
      let t := torusFirstStepModeCoordinates (lift (l (contractionResidualBlack hist a))) -
        torusFirstStepModeCoordinates (lift (m (contractionResidualWhite hist k)))
      momentumNorm (t.1,t.2) ≤ vacuumTreeSystole T / 4) →
    (∀ a k : Fin n,
      ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist
        (C.submatrix l m) (P.submatrix l m) k (Pi.single a 1)‖ * detMass ≤ cap) →
    let B := physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C (Fin.elim0 : Fin 0 → E) h Fin.elim0
    let B₀ := physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist P (Fin.elim0 : Fin 0 → E) h Fin.elim0
    ‖B - B₀‖ * detMass ≤ Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
      (‖physicalTorusOuterAmplitude D β ξ hT cut G.twist (torusFirstStepProjectSources T E 0) (h.1 0)‖ *
        ((n : ℝ)^2 * cap * ∑' t, mass t)) := by
  intro word label role f l m tree hist n C lift P mass hmass hC hshort hcofactor B B₀
  let L := outerResidualIntegral tree f.blackVertex f.whiteVertex hist
  let amp := (f.wickSign * (contractionHistorySign hist : ℂ)) *
    physicalTorusOuterAmplitude D β ξ hT cut G.twist (torusFirstStepProjectSources T E 0) (h.1 0)
  have hb : B = amp * L (C.submatrix l m) :=
    physicalT3_uvUnaryBBFFactor_eq_residual D β ξ hT cut G.twist h C
  have hb₀ : B₀ = amp * L (P.submatrix l m) :=
    physicalT3_uvUnaryBBFFactor_eq_residual D β ξ hT cut G.twist h P
  obtain ⟨hread, hbound⟩ := physicalT3_shortResidualPatch_mass_le_of_cofactorCaps S O 0
    tree h.2.2.1.property f.blackVertex f.whiteVertex hist (C.submatrix l m)
    (lift ∘ l) (lift ∘ m) hη hdet hcap hmass (fun i k => hC _ _) hshort hcofactor
  rw [hb, hb₀, ← mul_sub, norm_mul, mul_assoc]
  have he : ‖L (C.submatrix l m) - L (P.submatrix l m)‖ * detMass ≤
      Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
        ((n : ℝ)^2 * cap * ∑' t, mass t) := by
    change ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist (C.submatrix l m) -
      outerResidualIntegral tree f.blackVertex f.whiteVertex hist
        (fun i k => physicalVacuumNativeSiteImage S O 0 ((lift ∘ l) i) ((lift ∘ m) k) 0)‖ * detMass ≤ _
    rw [← hread]
    have hu := hbound Finset.univ
    rw [← Finset.sum_mul] at hu
    exact (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hdet).trans hu
  have ha : ‖amp‖ =
      ‖physicalTorusOuterAmplitude D β ξ hT cut G.twist (torusFirstStepProjectSources T E 0) (h.1 0)‖ := by
    obtain ⟨s, hs⟩ := f.wickSign_is_unit_sign
    simp only [amp, hs, norm_mul, firstTree_unitSign_norm, one_mul]
  rw [ha]
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (by ring)

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeMass
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # A common spatial rate on the actual regular residual rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer
open scoped Classical

/-- On the complete regular lift, the marked entry pays for a short
path and the full word and selected lines pay for a long path. Both
use a common rate derived from the shape cap and weighted lattice mass.
The displayed factor still contains the mixed cofactor; its count
is independent of the spatial estimate. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumFirstChange_regularResidual_winding_of_weightedCovariance
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    (u : a.Lifts hT)
    {w H s M : ℝ} (hw : 0 < w) (hH : 0 < H) (hs : 0 < s)
    (hshape : D.shapeConstant ≤ H) :
    let B := (T.scale : ℝ) / (24 * H)
    let L := (T.scale : ℝ) / (48 * H)
    let c := w * Real.sqrt ((48 * H * s)⁻¹)
    let decay := Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s))
    let i := a.outer
    let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords i.1))
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let x := vacuumRegularReferenceSlot a (vacuumRegularLiftReference D T hT e a.1 a.2.1)
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
    let Γ := rgPeriodLattice T.basis
    let lifted : Matrix (Fin (firstTreeRoleCount role .fastBlack)) (Fin (firstTreeRoleCount role .fastBlack)) ℂ :=
      fun b d => physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws d))
        (torusFirstStep_periodModeEquiv T (u.val.1 (f.blackVertex b) - u.val.1 (f.whiteVertex d)))
    let alloc v := sourceDirectionalDerivative
      (sourceAllocatedDirections a.1 (fun l => Pi.single (e l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (i.1 v)) 0
    let mass (x : HexCoord) := firstIntegrationSpatialWeight w x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j x‖
    Summable mass → (∑' x, mass x) ≤ M →
    ∀ (b d : Fin (firstTreeRoleCount role .fastBlack - tree.toList.length)),
      let p := contractionResidualBlack hist b
      let q := contractionResidualWhite hist d
      let xB := x (bs p) + (u.val.1 (f.blackVertex p)).val
      let xW := x (ws q) + (u.val.1 (f.whiteVertex q)).val
      let z := torusFirstStepModeCoordinates xB - torusFirstStepModeCoordinates xW
      let n := firstTreeRoleCount role .external
      let en := firstTreeBalancedRoleEnum role i.2.1.property
      let y (l : Fin ((firstTreeRoleCount role .fastBlack) +
          (firstTreeRoleCount role .fastBlack) + n)) :=
        rgIntegerDisplacement (torusFirstStepModeCoordinates (x (en l) + (u.val.1 (f.owner l)).val))
      let length := (∑ v, Real.sqrt (Metric.diam (Set.range (fun t => y ((f.words v).get t))))) +
        ∑ l : Fin tree.toList.length, Real.sqrt (dist
          (y (Fin.castAdd n (Fin.castAdd _ (jetKernelOneStepHistoryBlackEmbedding hist l))))
          (y (Fin.castAdd n (Fin.natAdd _ (jetKernelOneStepHistoryWhiteEmbedding hist l)))))
      let factor := ‖physicalVacuumOrderSign (m+1) i * (∏ v, alloc v) *
          contractionCovarianceProduct lifted hist‖ *
        ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C lifted d (Pi.single b 1)‖
      let row (γ : {γ : Γ // γ ≠ 0}) :=
        physicalVacuumFirstChangeRow D β ξ hT G cut S O r e (.regular j a u (.inr (.inr ((b,d),γ))))
      Summable (fun γ => ‖row γ‖) ∧
        (∑' γ, ‖row γ‖) ≤ decay * (factor * Real.exp (w * length) * M) := by
  intro B L c decay i slots role f bs ws tree hist x C Γ lifted alloc mass hmass hM
    b d p q xB xW z n en y length factor row
  have hperiod (γ : torusFirstStepModePeriodLattice T) (hγ : γ ≠ 0) :
      B + L ≤ momentumNorm (γ.val.1,γ.val.2) := by
    refine le_trans ?_ (torusFirstStep_modeSystole D hT γ hγ)
    have hH' : 6 * D.shapeConstant ≤ 6 * H := by linarith
    have hN : 0 ≤ (T.scale : ℝ) := Nat.cast_nonneg _
    refine le_trans ?_ (div_le_div_of_nonneg_left hN (mul_pos (by norm_num) D.shapeConstant_pos) hH')
    have he : B + L = (T.scale : ℝ) / (16 * H) := by
      dsimp only [B,L]
      ring
    rw [he]
    exact div_le_div_of_nonneg_left hN (by positivity) (by linarith)
  have hLB : Real.sqrt 2 * L ≤ B := by
    have hsq : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have h := mul_le_mul_of_nonneg_right hsq (show 0 ≤ L by dsimp [L]; positivity)
    exact h.trans_eq (by dsimp only [B,L]; ring)
  obtain ⟨hS,hBound⟩ := physicalVacuumFirstChange_residualMass_of_weightedCovariance
    D β ξ hT G cut S O r e j a u hw.le hperiod hmass b d
  have hsp := physicalVacuumFirstChange_regularLift_spatialReserve D hT e a u hw.le hLB
    (Fin.castAdd n (Fin.castAdd (firstTreeRoleCount role .fastBlack) p))
    (Fin.castAdd n (Fin.natAdd (firstTreeRoleCount role .fastBlack) q))
  have heq : Real.exp (-w * Real.sqrt L) = decay := by
    have hL : (48 * H * s)⁻¹ * ((T.scale : ℝ) * s) = L := by
      dsimp only [L]
      field_simp
    rw [← hL, Real.sqrt_mul (by positivity)]
    unfold decay c
    congr 1
    ring
  have hz : momentumNorm
      (y (Fin.castAdd n (Fin.castAdd (firstTreeRoleCount role .fastBlack) p)) -
        y (Fin.castAdd n (Fin.natAdd (firstTreeRoleCount role .fastBlack) q))) =
      momentumNorm (z.1,z.2) := by
    congr 1
    dsimp only [y,z,xB,xW,bs,ws,en,f,GaussianOccurrenceFamily.blackVertex,
      GaussianOccurrenceFamily.whiteVertex,firstTreeRoleBlackSlot,firstTreeRoleWhiteSlot,
      rgIntegerDisplacement, Prod.sub_def]
    push_cast
    rfl
  change _ ≤ Real.exp (-w * Real.sqrt L) * Real.exp (w * length) at hsp
  rw [hz] at hsp
  refine ⟨hS, ?_⟩
  have hfactor : 0 ≤ factor := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hrow : 0 ≤ ∑' x, mass x := tsum_nonneg fun _ => by dsimp only [mass,firstIntegrationSpatialWeight]; positivity
  change (∑' γ, ‖row γ‖) ≤
    factor * ((if momentumNorm (z.1,z.2) ≤ B then Real.exp (-w * Real.sqrt L) else 1) *
      ∑' x, mass x) at hBound
  have hs' := mul_le_mul hsp hM hrow (by positivity)
  refine hBound.trans ((mul_le_mul_of_nonneg_left hs' hfactor).trans_eq ?_)
  rw [heq]
  ring

end TiltedIsing.Impl.RG.Packet3


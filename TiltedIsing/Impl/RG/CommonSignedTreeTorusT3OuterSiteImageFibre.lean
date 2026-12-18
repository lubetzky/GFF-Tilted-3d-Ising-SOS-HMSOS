-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterAllocatedSiteMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteOrders
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Signed regrouping on the complete native UV image fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem tsum_product_images {Γ : Type*} {d : ℕ} (f : Fin d → Γ → ℂ)
    (hf : ∀ i, Summable (fun γ => ‖f i γ‖)) :
    (∑' u : Fin d → Γ, ∏ i, f i (u i)) = ∏ i, ∑' γ, f i γ := by
  induction d with
  | zero =>
    rw [tsum_fintype]
    simp
  | succ d ih =>
    let g (u : Fin d → Γ) := ∏ i : Fin d, f i.succ (u i)
    have hg : Summable (fun u => ‖g u‖) := by
      simp only [g, norm_prod]
      exact (jetKernelOneStep_fintype_product_rows (fun i : Fin d => fun γ => ‖f i.succ γ‖)
        (fun i => ∑' γ, ‖f i.succ γ‖) (fun _ _ => norm_nonneg _) (fun i => hf i.succ)
        (fun _ => le_rfl)).1
    let P (u : Γ × (Fin d → Γ)) := f 0 u.1 * g u.2
    calc
      _ = ∑' u, P ((Fin.consEquiv (fun _ : Fin (d+1) => Γ)).symm u) :=
        tsum_congr fun u => Fin.prod_univ_succ (fun i => f i (u i))
      _ = ∑' u, P u := (Fin.consEquiv (fun _ : Fin (d+1) => Γ)).symm.tsum_eq P
      _ = (∑' γ, f 0 γ) * ∑' u, g u := (tsum_mul_tsum_of_summable_norm (hf 0) hg).symm
      _ = _ := by rw [Fin.prod_univ_succ, show (∑' u, g u) =
          ∏ i : Fin d, ∑' γ, f i.succ γ from ih (fun i => f i.succ) (fun i => hf i.succ)]

/-- Each signed UV outgoing coefficient has an absolutely summable
image series at a fixed quotient site. -/
theorem physicalT3_outerSiteLine_summable_norm
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (Fintype.card Q[T]) × Fin 2) (q : Q[T]) (o : Q[T] → HexCoord)
    (ho : ∀ q, (o q : Q[T]) = q) :
    Summable (fun γ : Γ[T] => ‖physicalT3OuterSiteLine cut G.twist r p.2
      (o (rgBerezinCoordinateIndex T p.1)) (o q) γ‖) := by
  let j := out.symm (q, decide (p.2 = 0))
  have hj : quotientHex (rgPeriodLattice T.basis) (o q, decide (p.2 = 0)) = out j := by
    change _ = out (out.symm _)
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (ho _) rfl
  obtain ⟨hs, _⟩ := physicalTorusOuterOutgoingImage_hasSum cut G.twist r out p j
    (o (rgBerezinCoordinateIndex T p.1)) (o q, decide (p.2 = 0)) (ho _) hj
  simpa only [physicalT3OuterSiteLine, norm_mul] using hs.mul_left
    ‖physicalT3OuterOutgoingSiteUnit T G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) (decide (p.2 = 0))‖

/-- The signed remainder of a fixed UV history at its original ordered
emitted sites is the full native image sum, with its BBF factor attached.
A subsequent linear field map can act on the emitted site word, so its
application does not change the image carrier or its coefficient. -/
theorem physicalT3_outerAllocated_projectedWord_eq_siteImageSum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d k n : ℕ} {J : Finset (RGTorusEdgeOrbit T)}
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (h : PhysicalTorusOuterHistory J k n) (b : ℂ) (o : Q[T] → HexCoord)
    (ho : ∀ q, (o q : Q[T]) = q)
    {m : ℕ} (M : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace m) :
    let p := physicalT3OuterEmittingLabel h
    let W := ExteriorAlgebra.ιMulti ℂ (physicalT3OuterEmittedDegree h) (M := GeneratorSpace m)
    b • W (fun i => M (physicalTorusOuterSiteMap G O cut r out (physicalTorusOuterWordVector (p i)))) =
      ∑ x : Fin (physicalT3OuterEmittedDegree h) → Q[T],
        (∑' γ : Fin (physicalT3OuterEmittedDegree h) → Γ[T],
          physicalT3OuterAllocatedSiteAmplitude cut G.twist r h o b (fun i => (x i, γ i))) •
          W (fun i => M (physicalT3OuterProjectedSite G O (p i).2 (x i))) := by
  classical
  intro p W
  let c (i : Fin (physicalT3OuterEmittedDegree h)) (q : Q[T]) (γ : Γ[T]) :=
    physicalT3OuterSiteLine cut G.twist r (p i).2
      (o (rgBerezinCoordinateIndex T (p i).1)) (o q) γ
  let v i (q : Q[T]) := M (physicalT3OuterProjectedSite G O (p i).2 q)
  have hsite (i : Fin (physicalT3OuterEmittedDegree h)) :
      M (physicalTorusOuterSiteMap G O cut r out (physicalTorusOuterWordVector (p i))) =
        ∑ q, (∑' γ, c i q γ) • v i q := by
    rw [physicalT3_outerSiteMap_eq_signedSiteSum G O cut r out (p i) _ o (ho _) ho]
    simp only [map_sum, map_smul, c, v]
  have hc (x : Fin (physicalT3OuterEmittedDegree h) → Q[T]) :
      (∑' γ : Fin (physicalT3OuterEmittedDegree h) → Γ[T],
        physicalT3OuterAllocatedSiteAmplitude cut G.twist r h o b (fun i => (x i, γ i))) =
        b * ∏ i, ∑' γ, c i (x i) γ := by
    have hfactor (γ : Fin (physicalT3OuterEmittedDegree h) → Γ[T]) :
        physicalT3OuterAllocatedSiteAmplitude cut G.twist r h o b (fun i => (x i, γ i)) =
          b * ∏ i, c i (x i) (γ i) := by
      simp only [physicalT3OuterAllocatedSiteAmplitude, c, p]
    simp_rw [hfactor]
    rw [tsum_mul_left, tsum_product_images _ (fun i =>
      physicalT3_outerSiteLine_summable_norm G cut r out (p i) (x i) o ho)]
  have he := congrArg (fun l => b • W l) (funext hsite)
  refine he.trans ?_
  change b • W.toMultilinearMap (fun i => ∑ q, (∑' γ, c i q γ) • v i q) = _
  rw [W.toMultilinearMap.map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [W.toMultilinearMap.map_smul_univ, smul_smul, hc x]
  rfl

/-- The absorbed retained map is the same outgoing site map followed
by the inverse jet factor and the requested native shell projection. -/
theorem physicalT3_outerRetainedSiteMap_eq_postcompose
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2) :
    physicalTorusUVRetainedSiteMap G S O cut r out j =
      ((G.projection (physicalNativeShellChart (movingNativeChart O)) (if j = 0 then 0 else 1)).comp
        (physicalTorusFieldDiagonalScaling fun i => (physicalTorusUVJetFactor G S O j i)⁻¹)).comp
        (physicalTorusOuterSiteMap G O cut r out) := by
  ext x
  rfl

end TiltedIsing.Impl.RG.Packet3

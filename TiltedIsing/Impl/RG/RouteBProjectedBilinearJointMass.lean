-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedJointMajorant
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceProjected
import all TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearHalfScale

/-! # Joint summability from a source-pinned bilinear mass -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open Packet3 Lozenge

/-- A finite source-pinned mass and an absolutely summable anchor profile give a
jointly summable translated bilinear row. -/
theorem packet8RouteB_joint_bilinear_of_mass
    {A : Type*} (shift : A → (Fin 2 → Pt)) (f : A → ℝ)
    (hf₀ : ∀ a, 0 ≤ f a) (hf : Summable f)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    (K : SourceBilinearKernel) (hK : sourceBilinearMass κ s K < ⊤)
    (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) :
    Summable (fun p : A × (Fin 2 → Pt) => f p.1 * ‖K a m (p.2 - shift p.1)‖) := by
  rw [sourceBilinearMass_eq_sum] at hK
  have hSector : sectorMass κ s (K a) < ⊤ :=
    (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a)).trans_lt hK
  have hrow : Summable (fun x => ‖K a m x‖) := sector_summable hs hκ _ hSector m
  exact packet8RouteB_joint_translated_majorant shift f (fun x => ‖K a m x‖)
    hf₀ (fun _ => norm_nonneg _) hf hrow

/-- Covariance identifies each translated singleton row with the origin row. -/
theorem packet8RouteB_joint_singleton_of_mass
    {p : Fin 2 → ℝ × ℝ} (U : SourceWord → Raw)
    (hCov : PhysicalT2SourceCovariant p U) (t : Fin 3) (A : Pt → ℂ)
    (hA : Summable (fun z => ‖A z‖)) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    (hK : sourceBilinearMass κ s (bilinear (0,t) (U [(0,t)])) < ⊤)
    (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) :
    Summable (fun p : Pt × (Fin 2 → Pt) =>
      ‖A p.1 * U [(p.1,t)] 2 (fun i => (a i,m i)) p.2‖) := by
  have h := packet8RouteB_joint_bilinear_of_mass (fun z => fun _ => anchor (z,t))
    (fun z => ‖A z‖) (fun _ => norm_nonneg _) hA hκ hs _ hK a m
  apply h.congr
  intro z
  have hc := hCov.norm_translate (anchor (z.1,t)) [(0,t)] 2
    (fun i => (a i,m i)) (fun i => z.2 i - anchor (z.1,t))
  have he : physicalT2ShiftEdge (anchor (z.1,t)) (0,t) = (z.1,t) := by
    ext <;> simp [physicalT2ShiftEdge, anchor, selectedPatchFourierCoord,
      firstTreePlanarOccurrence, blackVertex]
  have hc' : ‖U [(0,t)] 2 (fun i => (a i,m i))
      (fun i => z.2 i - anchor (z.1,t))‖ =
      ‖U [(z.1,t)] 2 (fun i => (a i,m i)) z.2‖ := by
    simpa only [List.map_cons, List.map_nil, he, sub_add_cancel] using hc.symm
  have hzero : anchor (0,t) = 0 := by
    ext <;> simp [anchor, firstTreePlanarOccurrence, blackVertex, selectedPatchFourierCoord]
  simpa only [norm_mul, bilinear, hzero, add_zero, Pi.sub_apply] using
    congrArg (fun r : ℝ => ‖A z.1‖ * r) hc'

/-- The covariant row remains absolutely summable when paired with two low tests. -/
theorem packet8RouteB_joint_singleton_lowTest_of_mass
    {p : Fin 2 → ℝ × ℝ} (U : SourceWord → Raw)
    (hCov : PhysicalT2SourceCovariant p U) (t : Fin 3) (A : Pt → ℂ)
    (hA : Summable (fun z => ‖A z‖)) {κ s R : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    (hK : sourceBilinearMass κ s (bilinear (0,t) (U [(0,t)])) < ⊤)
    (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) (φ : JetLowFamily R 2) :
    Summable (fun p : Pt × (Fin 2 → Pt) =>
      ‖A p.1 * U [(p.1,t)] 2 (fun i => (a i,m i)) p.2 *
        ∏ i, φ.jetValue i (a i,m i) (p.2 i)‖) := by
  let B := ∏ i, ∫ k, ‖((φ i (a i)).jet (m i)).density k‖
    ∂((φ i (a i)).jet (m i)).spectralMeasure
  have hrow := packet8RouteB_joint_singleton_of_mass U hCov t A hA hκ hs hK a m
  have htest (x : Pt × (Fin 2 → Pt)) :
      ‖∏ i, φ.jetValue i (a i,m i) (x.2 i)‖ ≤ B := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => ((φ i (a i)).jet (m i)).norm_value_le _)
  exact (summable_mul_of_bounded_norm (B := B) hrow htest).norm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

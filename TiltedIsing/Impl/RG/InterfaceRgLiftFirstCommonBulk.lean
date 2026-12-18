-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstPlanarCoefficient
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusCoefficient
import TiltedIsing.Impl.RG.HmsosRgLiftCarrier
import TiltedIsing.Impl.RG.CanonicalCompletionExceptions

/-! # A fixed lift realizing the common-bulk coefficient field -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section
local instance liftFirstCommonBulkTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

variable (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
variable {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ))
variable (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
variable (P : RGTorusPattern T)

local notation "W" => hmsosRgPattern T n a b hΛ P.val
local notation "hW" => hmsosRgPattern_black T n a b hΛ P.val
local notation "hc" => hmsosRgPattern_connected T n a b hΛ P
local notation "D" => periodicLocalityCutoff K hK * (n : ℕ)
local notation "hD" => liftFirst_smallSheet_enoughRoom K hK hn
local notation "hcen" => liftFirst_exists_liftCenter W hW hc
local notation "F" => rgGeometricLift W (Classical.choose hcen) (D + 1)

/-- Use the same centroid-ball lift as the small-pattern torus branch.
The lift is fixed independently of the perturbation and temperature. -/
def interfaceRgLiftFirstGeometricLift (hs : IsSmallCanonicalPattern K hK W) : RGPlanarPattern := by
  apply hmsosRgPatternOfEdges F
  · exact fun e he => ((mem_rgGeometricLift W (Classical.choose hcen) (D + 1) e).mp he).2.2.1
  · exact rgGeometricLift_matching W (hmsosRgPattern_matching T n a b hΛ P.val P.2.2.1)
      (hcen).choose _ (by have h := hD; linarith)
  · exact rgGeometricLift_connected W hW (hcen).choose D hD hs (hcen).choose_spec hc
  · exact fun e he => ((mem_rgGeometricLift W (Classical.choose hcen) (D + 1) e).mp he).2.2.2.1

private theorem liftFirstGeometricLift_edges (hs : IsSmallCanonicalPattern K hK W) :
    hmsosRgPlanarEdges (interfaceRgLiftFirstGeometricLift K hK hn T hΛ P hs) = F := by
  exact hmsosRgPatternOfEdges_edges F _ _ _ _

/-- The fixed lift projects to the exact torus edge set and preserves the
number of dimers. Its coefficient equals the all-sector torus reader. -/
theorem interfaceRgLiftFirstGeometricLift_spec (hs : IsSmallCanonicalPattern K hK W) :
    let Q := interfaceRgLiftFirstGeometricLift K hK hn T hΛ P hs
    (∀ e, e ∈ P.1 ↔ ∃ f ∈ Q.1.1, e = rgPlanarEdgeOrbit T f) ∧
      rgTorusPatternSize P = rgPlanarPatternSize Q ∧
      ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (t β : ℝ)
        (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
        (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R),
        interfaceRgTorusCoefficientLiftFirst U K hK hn t β hβ L hL R hR T hΛ P =
          interfaceRgPlanarCoefficientLiftFirst U t β L R Q := by
  intro Q
  have he : hmsosRgPlanarEdges Q = F := liftFirstGeometricLift_edges K hK hn T hΛ P hs
  have him : Finset.image (projectPeriodicTile n a b) F = W :=
    rgGeometricLift_image W hW (hcen).choose D hs (hcen).choose_spec
  have hinj : Set.InjOn (projectPeriodicTile n a b) (F : Set _) :=
    rgGeometricLift_injective W (hcen).choose (D + 1) (by have h := hD; linarith)
  have hcode (f : HexVertex × HexVertex) (hf : f.1.2 = true) :
      hmsosRgTile T n a b hΛ (rgPlanarEdgeOrbit T f) = projectPeriodicTile n a b f := by
    apply Prod.ext
    · change rgQuotientVertexEquiv hΛ (quotientHex _ (if f.1.2 then f.1 else blackVertex f.2.1)) = _
      rw [hf, ite_eq_left rfl, hmsosRgVertex_mk]
      simp only [projectPeriodicTile, hf, ite_true]
    · rfl
  have projects : (hmsosRgPlanarEdges Q).image (rgPlanarEdgeOrbit T) = P.1 := by
    apply hmsosRgPattern_injective T n a b hΛ
    change ((hmsosRgPlanarEdges Q).image (rgPlanarEdgeOrbit T)).image (hmsosRgTile T n a b hΛ) = W
    rw [he, Finset.image_image]
    calc
      _ = Finset.image (projectPeriodicTile n a b) F := Finset.image_congr (fun f hf =>
        hcode f (((mem_rgGeometricLift W (hcen).choose (D + 1) f).mp hf).2.2.2.1))
      _ = W := him
  refine ⟨?_, ?_, ?_⟩
  · intro e
    rw [← projects, Finset.mem_image]
    simp only [← hmsosRgPlanarEdges_coe, Finset.mem_coe, eq_comm]
  · change P.val.card = Q.1.1.ncard
    rw [← hmsosRgPlanarEdges_coe, Set.ncard_coe_finset, he, ← Finset.card_image_of_injOn hinj,
      him, hmsosRgPattern_card]
  · intro C₀ U t β hβ L hL R hR
    unfold interfaceRgTorusCoefficientLiftFirst interfaceRgPlanarCoefficientLiftFirst
    dsimp only
    rw [dite_eq_left hs, he]
    exact auxiliaryLiftFirstSmallCoefficient_eq_planarWindowValues U (by omega) W hW hc (hcen).choose
      D hD hs (hcen).choose_spec t β hβ L hL R hR

-- Statement (Remark 4.5 [`rem:rg-sources`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- For the fixed compact slope carrier, one positive linear size threshold
-- and one lift work at every admissible torus shape. The lift projects
-- edge by edge, preserves size, and computes the same exact coefficient
-- at every weight temperature and enlargement scale.
theorem interfaceRgLiftFirst_common_bulk :
    ∃ c : ℝ, 0 < c ∧
      ∃ lift : ∀ (T : RGTorusShape), T ∈ hmsosRgTori K → (P : RGTorusPattern T) →
          (rgTorusPatternSize P : ℝ) < c * ((T.scale : ℕ) : ℝ) → RGPlanarPattern,
        ∀ (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T)
          (hs : (rgTorusPatternSize P : ℝ) < c * ((T.scale : ℕ) : ℝ)),
          let Q := lift T hT P hs
          let p := hmsosRgShapePeriods T hT
          (∀ e, e ∈ P.1 ↔ ∃ f ∈ Q.1.1, e = rgPlanarEdgeOrbit T f) ∧
            rgTorusPatternSize P = rgPlanarPatternSize Q ∧
            ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (t β : ℝ)
              (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
              (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R),
              interfaceRgTorusCoefficientLiftFirst U K hK (n := p.1)
                (a := p.2.1) (b := p.2.2) (hmsosRgShapePeriods_spec T hT).1.1
                t β hβ L hL R hR T (hmsosRgShapePeriods_lattice T hT) P =
                interfaceRgPlanarCoefficientLiftFirst U t β L R Q := by
  obtain ⟨c, hc₀, hex⟩ := canonicalCompletion_exception_size K hK
  have small (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T)
      (hs : (rgTorusPatternSize P : ℝ) < c * ((T.scale : ℕ) : ℝ)) :
      IsSmallCanonicalPattern K hK
        (hmsosRgPattern T (hmsosRgShapePeriods T hT).1 (hmsosRgShapePeriods T hT).2.1
          (hmsosRgShapePeriods T hT).2.2 (hmsosRgShapePeriods_lattice T hT) P.1) := by
    by_contra hlarge
    let p := hmsosRgShapePeriods T hT
    let hL := hmsosRgShapePeriods_lattice T hT
    have h := hex p.1 p.2.1 p.2.2 _ (hmsosRgPattern_connected T _ _ _ hL P) hlarge
    rw [hmsosRgPattern_card, ← hmsosRgShapePeriods_scale T hT] at h
    exact (not_le_of_gt hs) h
  refine ⟨c, hc₀, fun T hT P hs => interfaceRgLiftFirstGeometricLift K hK
    (hmsosRgShapePeriods_spec T hT).1.1 T (hmsosRgShapePeriods_lattice T hT) P (small T hT P hs), ?_⟩
  intro T hT P hs
  exact interfaceRgLiftFirstGeometricLift_spec K hK
    (hmsosRgShapePeriods_spec T hT).1.1 T (hmsosRgShapePeriods_lattice T hT) P (small T hT P hs)

end
end TiltedIsing.Impl.RG

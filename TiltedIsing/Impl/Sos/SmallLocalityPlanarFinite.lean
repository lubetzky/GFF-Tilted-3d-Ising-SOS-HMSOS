-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityPlanarFootprints
import TiltedIsing.Impl.Interface.FirstFiberIncidence

/-! # Finiteness of physical planar footprints

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Finite transverse windows and fiber ends imply that
the full oriented dot-and-wall footprint is finite, including reversed
wall faces. No monotonicity of the other two coordinates is needed.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Fiber ends are uniform on any finite transverse window. -/
theorem sosSmallLocality_finiteWindow_ends (i : Fin 3) (σ : Cube → Bool)
    (hσ : HasFiberEnds i σ) (N : Set Square) (hN : N.Finite) :
    ∃ L R : ℤ, ∀ c : Cube, axisPlanePoint i c ∈ N →
      (cubeCoord c i < L → σ c = true) ∧ (R ≤ cubeCoord c i → σ c = false) := by
  let low (x : Square) := Classical.choose (hσ (axisSortingFiberBase i x)).1
  let high (x : Square) := Classical.choose (hσ (axisSortingFiberBase i x)).2
  obtain ⟨L, hL⟩ := (hN.image low).bddBelow
  obtain ⟨R, hR⟩ := (hN.image high).bddAbove
  refine ⟨L, R, ?_⟩
  intro c hc
  have hbase : setCubeCoord (axisSortingFiberBase i (axisPlanePoint i c)) i
      (cubeCoord c i) = c := by fin_cases i <;> rfl
  constructor
  · intro hz
    have hz' : cubeCoord c i < low (axisPlanePoint i c) :=
      lt_of_lt_of_le hz (hL ⟨_, hc, rfl⟩)
    have he := Classical.choose_spec (hσ (axisSortingFiberBase i (axisPlanePoint i c))).1
      (cubeCoord c i) hz'
    simpa only [fiber, hbase] using he
  · intro hz
    have hz' : high (axisPlanePoint i c) ≤ cubeCoord c i :=
      le_trans (hR ⟨_, hc, rfl⟩) hz
    have he := Classical.choose_spec (hσ (axisSortingFiberBase i (axisPlanePoint i c))).2
      (cubeCoord c i) hz'
    simpa only [fiber, hbase] using he

/-- The full oriented footprint is finite for a finite transverse window.
The direction label distinguishes all three bond directions and both
occupied-side labels are retained. -/
theorem sosSmallLocality_axisReferenceFootprint_finite (i : Fin 3) (σ : Cube → Bool)
    (hσ : HasFiberEnds i σ) (N : Set Square) (hN : N.Finite) :
    (axisReferenceFootprint i σ N).Finite := by
  obtain ⟨L, R, hends⟩ := sosSmallLocality_finiteWindow_ends i σ hσ N hN
  let B : Set Cube := (fun p : Square × ℤ => axisUnrotateCube i (p.1.1, p.1.2, p.2)) ''
    (N ×ˢ Set.Icc (L - 1) R)
  have hB : B.Finite := (hN.prod (Set.finite_Icc _ _)).image _
  apply ((hB.prod (Set.finite_univ : (Set.univ : Set (Fin 3)).Finite)).prod
    (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset
  intro q hq
  have hc : axisPlanePoint i q.1.1 ∈ N := hq.2.1
  have hc' : axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ N := hq.2.2
  have hz : cubeCoord q.1.1 i ≤ cubeCoord (q.1.1 + TiltedIsing.unitVec q.1.2) i ∧
      cubeCoord (q.1.1 + TiltedIsing.unitVec q.1.2) i ≤ cubeCoord q.1.1 i + 1 := by
    rcases q with ⟨⟨c,j⟩,b⟩
    fin_cases i <;> fin_cases j <;>
      simp [cubeCoord, TiltedIsing.unitVec]
  have hlow : L - 1 ≤ cubeCoord q.1.1 i := by
    by_contra hn
    have h₀ := (hends q.1.1 hc).1 (by omega)
    have h₁ := (hends (q.1.1 + TiltedIsing.unitVec q.1.2) hc').1 (by omega)
    exact hq.1.1 (h₀.trans h₁.symm)
  have hhigh : cubeCoord q.1.1 i ≤ R := by
    by_contra hn
    have h₀ := (hends q.1.1 hc).2 (by omega)
    have h₁ := (hends (q.1.1 + TiltedIsing.unitVec q.1.2) hc').2 (by omega)
    exact hq.1.1 (h₀.trans h₁.symm)
  refine ⟨⟨?_, Set.mem_univ _⟩, Set.mem_univ _⟩
  refine ⟨(axisPlanePoint i q.1.1, cubeCoord q.1.1 i), ⟨hc, hlow, hhigh⟩, ?_⟩
  exact axisUnrotateCube_axisRotateCube i q.1.1

/-- Radius-two neighborhoods of finite planar supports are finite. -/
theorem sosSmallLocality_nbhd2_finite (D : Set Square) (hD : D.Finite) :
    (nbhd2 D).Finite := by
  let B : Set Square := ⋃ x ∈ D, Set.Icc (x.1 - 2, x.2 - 2) (x.1 + 2, x.2 + 2)
  have hB : B.Finite := hD.biUnion (fun x _ => Set.finite_Icc _ _)
  apply hB.subset
  intro y hy
  obtain ⟨x, hx, hd⟩ := mem_nbhd2_exists hy
  apply Set.mem_iUnion₂.mpr
  refine ⟨x, hx, ?_⟩
  simp only [sqStarDist_eq_supDist, max_le_iff] at hd
  change (x.1 - 2 ≤ y.1 ∧ x.2 - 2 ≤ y.2) ∧
    y.1 ≤ x.1 + 2 ∧ y.2 ≤ x.2 + 2
  omega

namespace SosLocalPlanarHistory
variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}

/-- The actual changed fibers of each planar candidate are finite; the
support is determined by its configuration, not chosen independently. -/
theorem defectSupport_finite (hS : S.Finite) (i : Fin 3)
    (τ σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S) :
    (axisDefectSupport i σ.1 τ.1).Finite :=
  (hS.image (axisPlanePoint i)).subset
    (sosSmallLocality_lifted_pair_support_subset φ S i σ τ)

theorem outerFootprint_finite (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (d : h.OuterDefect) : (h.outerFootprint d).Finite := by
  apply sosSmallLocality_axisReferenceFootprint_finite
  · exact hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 (Classical.choose_spec φ.2) 0
  · exact sosSmallLocality_nbhd2_finite _
      (defectSupport_finite hS 0 (sosSmallLocality_baseState φ S) d.1.1)

theorem innerFootprint_finite (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (d : h.InnerDefect) : (h.innerFootprint d).Finite := by
  apply sosSmallLocality_axisReferenceFootprint_finite
  · exact sosSmallLocality_finiteChange_hasFiberEnds φ.1 h.intermediate.1 S hS
      h.intermediate.2 1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 (Classical.choose_spec φ.2) 1)
  · exact sosSmallLocality_nbhd2_finite _
      (defectSupport_finite hS 1 h.intermediate d.1.1)

/-- A carried face has finitely many possible owners, each with a finite
physical footprint. No uniqueness of the creating owner is assumed. -/
theorem faceCarrier_finite (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (q : OrientedReferenceFace) : (h.faceCarrier q).Finite := by
  have hF : (⋃ d : h.OuterDefect, h.outerFootprint d).Finite :=
    Set.finite_iUnion (fun d => h.outerFootprint_finite hS d)
  apply ((Set.finite_singleton q).union hF).subset
  rintro r (hr | ⟨d, hd, _, hr⟩)
  · exact Or.inl hr.1
  · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨d, hd⟩, hr⟩)

theorem carriedFootprint_finite (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (d : h.InnerDefect) : (h.carriedFootprint d).Finite :=
  (h.innerFootprint_finite hS d).biUnion (fun q _ => h.faceCarrier_finite hS q)

theorem assignedFootprint_finite (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (d : h.Defect) : (h.assignedFootprint d).Finite := by
  cases d with
  | inl d => exact h.outerFootprint_finite hS d
  | inr d => exact h.carriedFootprint_finite hS d

theorem footprint_finite (h : SosLocalPlanarHistory φ S) (hS : S.Finite) :
    h.footprint.Finite := Set.finite_iUnion (fun d => h.assignedFootprint_finite hS d)

theorem componentFootprint_finite (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (C : h.overlapGraph.ConnectedComponent) : (h.componentFootprint C).Finite := by
  apply (h.footprint_finite hS).subset
  intro r hr
  obtain ⟨d, _, hd⟩ := Set.mem_iUnion₂.mp hr
  exact Set.mem_iUnion.mpr ⟨d, hd⟩

end SosLocalPlanarHistory

end
end TiltedIsing.Impl.Sos
end

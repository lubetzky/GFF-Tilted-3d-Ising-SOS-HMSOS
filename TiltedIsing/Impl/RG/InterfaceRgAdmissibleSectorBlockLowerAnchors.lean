-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerCollars
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockFirstExit
import TiltedIsing.Impl.Interface.GraphSurfaceFootprint
import TiltedIsing.Impl.Interface.AxisNeighborhoodPaths
import TiltedIsing.Impl.Interface.IsolatedStageEnergy
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageEnds
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Anchoring the lower sorting collars in a common pattern lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The changed vertical interval reaches an endpoint of the old reference dot. -/
theorem verticalDot_anchored {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (root : P.liftSupport)
    {σ τ : Cube → Bool} {a b : Square → ℤ}
    (hσ : AxisHeightGraph 2 σ a) (hτ : AxisHeightGraph 2 τ b)
    (hs : ∀ c, σ c ≠ τ c → ∀ j, hexTri c j ∈ P.liftSupport)
    {c : Cube} (hc : IsWCube (P.liftComponent root) c) (hd : σ c ≠ τ c) :
    ∃ x, IsWCube (P.liftComponent root) x ∧ σ x ≠ τ x ∧
      Relation.ReflTransGen (fun y z => (σ y ≠ τ y) ∧ (σ z ≠ τ z) ∧
        interfaceCubeFaceAdjacent y z) c x ∧
      (x = axisColumnCube 2 (squareOfCube c) (b (squareOfCube c) - 1) ∨
       x = axisColumnCube 2 (squareOfCube c) (b (squareOfCube c))) := by
  let z := squareOfCube c
  let x (k : ℤ) := axisColumnCube 2 z k
  have hck : x c.2.2 = c := by cases c; rfl
  let R (y z : Cube) := (σ y ≠ τ y) ∧ (σ z ≠ τ z) ∧ interfaceCubeFaceAdjacent y z
  have step (k l : ℤ) (hkl : interfaceCubeFaceAdjacent (x k) (x l))
      (hk : IsWCube (P.liftComponent root) (x k)) (hl : σ (x l) ≠ τ (x l)) :
      IsWCube (P.liftComponent root) (x l) := by
    obtain ⟨j, hj⟩ := auxiliaryFaceNeighbor_meets hk hkl
    exact hexTri_all_mem_of_one (fun _ _ hv hw h => liftComponent_closed P root hv hw h)
      (x l) (hs _ hl) hj
  have inequality : ¬ (c.2.2 < a z ↔ c.2.2 < b z) := by
    intro he
    apply hd
    rw [← hck, hσ, hτ]
    exact decide_eq_decide.mpr he
  by_cases h : c.2.2 < b z
  · have ha : a z ≤ c.2.2 := by
      by_contra! ha
      exact inequality (iff_of_true ha h)
    have changes (k : ℤ) (hl : c.2.2 ≤ k) (hu : k ≤ b z - 1) : σ (x k) ≠ τ (x k) := by
      have hnot : ¬k < a z := by omega
      have hlt : k < b z := by omega
      change σ (axisColumnCube 2 z k) ≠ τ (axisColumnCube 2 z k)
      rw [hσ, hτ]
      simp [hnot, hlt]
    have anchored (k : ℤ) (hl : c.2.2 ≤ k) :
        k ≤ b z - 1 → IsWCube (P.liftComponent root) (x k) ∧ Relation.ReflTransGen R c (x k) := by
      induction k, hl using Int.leInduction with
      | base => exact fun _ => hck.symm ▸ ⟨hc, Relation.ReflTransGen.refl⟩
      | succ k hl ih =>
        intro hu
        have hp := ih (by omega)
        have he : interfaceCubeFaceAdjacent (x k) (x (k + 1)) :=
          ⟨2, Or.inl (axisColumnCube_succ 2 z k)⟩
        have hd' := changes (k + 1) (by omega) hu
        exact ⟨step k (k + 1) he hp.1 hd', hp.2.tail ⟨changes k hl (by omega), hd', he⟩⟩
    have hp := anchored (b z - 1) (by omega) le_rfl
    exact ⟨x (b z - 1), hp.1, changes _ (by omega) le_rfl, hp.2, Or.inl rfl⟩
  · have ha : c.2.2 < a z := by
      by_contra! ha
      exact inequality (iff_of_false (not_lt.mpr ha) h)
    have changes (k : ℤ) (hu : k ≤ c.2.2) (hl : b z ≤ k) : σ (x k) ≠ τ (x k) := by
      have hnot : ¬k < b z := by omega
      have hlt : k < a z := by omega
      change σ (axisColumnCube 2 z k) ≠ τ (axisColumnCube 2 z k)
      rw [hσ, hτ]
      simp [hnot, hlt]
    have anchored (k : ℤ) (hu : k ≤ c.2.2) :
        b z ≤ k → IsWCube (P.liftComponent root) (x k) ∧ Relation.ReflTransGen R c (x k) := by
      induction k, hu using Int.leInductionDown with
      | base => exact fun _ => hck.symm ▸ ⟨hc, Relation.ReflTransGen.refl⟩
      | pred k hu ih =>
        intro hl
        have he : x k = x (k - 1) + TiltedIsing.unitVec 2 := by
          simpa [x] using axisColumnCube_succ 2 z (k - 1)
        have hp := ih (by omega)
        have hstep : interfaceCubeFaceAdjacent (x k) (x (k - 1)) := ⟨2, Or.inr he⟩
        have hd' := changes (k - 1) (by omega) hl
        exact ⟨step k (k - 1) hstep hp.1 hd', hp.2.tail ⟨changes k hu (by omega), hd', hstep⟩⟩
    have hp := anchored (b z) (by omega) le_rfl
    exact ⟨x (b z), hp.1, changes _ (by omega) le_rfl, hp.2, Or.inr rfl⟩

private theorem lowerCollar_in_lift {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (root : P.liftSupport)
    (i : Fin 3) {σ τ : Cube → Bool} {a b h : Square → ℤ}
    (hσ : AxisHeightGraph 2 σ a) (hτ : AxisHeightGraph 2 τ b) (hg : AxisHeightGraph i τ h)
    (hs : ∀ c, σ c ≠ τ c → ∀ j, hexTri c j ∈ P.liftSupport)
    (hw : ∀ c, σ c ≠ τ c → ∀ f ∈ axisReferenceFootprint i τ (nbhd2 {axisPlanePoint i c}),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftSupport)
    {c : Cube} (hc : IsWCube (P.liftComponent root) c) (hd : σ c ≠ τ c) :
    ∀ f ∈ axisReferenceFootprint i τ (nbhd2 {axisPlanePoint i c}),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root := by
  let W := P.liftComponent root
  let Z (x : Cube) := nbhd2 {axisPlanePoint i x}
  let F (x : Cube) := axisReferenceFootprint i τ (Z x)
  have transport (x : Cube) (hx : σ x ≠ τ x) {f g : OrientedReferenceFace}
      (hf : f ∈ F x) (hg' : g ∈ F x)
      (hfW : ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) :
      ∀ v ∈ projectedPlaquetteTriangles g.1, v ∈ W := by
    have toCenter (w : Square) (hw : w ∈ Z x) :
        Relation.ReflTransGen
          (fun u v => u ∈ Z x ∧ v ∈ Z x ∧ SqAdj u v) w (axisPlanePoint i x) := by
      obtain ⟨w', hw', hd⟩ := mem_nbhd2_exists hw
      have he : w' = axisPlanePoint i x := Set.mem_singleton_iff.mp hw'
      rw [he] at hd
      exact nbhd2_path_to_center (D := {axisPlanePoint i x}) (by simp) hd
    have toDot (f : OrientedReferenceFace) (hf : f ∈ F x) :
        PatchFaceReach (F x) f (axisColumnDot i (axisPlanePoint i x) (h (axisPlanePoint i x))) :=
      (axisReferenceFootprint_faceToDot i τ h hg (Z x) f hf).trans
        (axisReferenceFootprint_dotPath i τ h hg (Z x) hf.2.1 (toCenter _ hf.2.1))
    exact facePath_in_lift_of_supported P root (hw x hx) ((toDot f hf).trans (toDot g hg').symm) hfW
  obtain ⟨x, hx, hxd, hreach, hpos⟩ := verticalDot_anchored P root hσ hτ hs hc hd
  let z := squareOfCube c
  let f := axisColumnDot 2 z (b z)
  have hstep : f.1.1 + TiltedIsing.unitVec f.1.2 = axisColumnCube 2 z (b z) := by
    change axisColumnCube 2 z (b z - 1) + TiltedIsing.unitVec 2 = _
    rw [← axisColumnCube_succ]
    congr 1
    omega
  change x = f.1.1 ∨ x = axisColumnCube 2 z (b z) at hpos
  rw [← hstep] at hpos
  have hfW : ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W := by
    intro v hv
    rcases hpos with hpos | hpos
    · obtain ⟨j, hj⟩ := face_mem_hexTri f.1.1 f.1.2 v hv
      rw [hj, ← hpos]
      exact hx j
    · obtain ⟨j, hj⟩ := face_mem_hexTri_succ f.1.1 f.1.2 v hv
      rw [hj, ← hpos]
      exact hx j
  have self (y : Cube) : axisPlanePoint i y ∈ Z y :=
    mem_nbhd2_of_sqStarDist_le (a := axisPlanePoint i y) (by simp)
      (by simp [sqStarDist_eq_supDist])
  have near {y z : Cube} (hyz : interfaceCubeFaceAdjacent y z) : axisPlanePoint i z ∈ Z y := by
    obtain ⟨j, hj | hj⟩ := hyz
    · subst z
      exact (axisBondColumns_mem_nbhd2 i {axisPlanePoint i y} (y, j) (Or.inl (by simp))).2
    · subst y
      exact (axisBondColumns_mem_nbhd2 i {axisPlanePoint i (z + TiltedIsing.unitVec j)} (z, j)
        (Or.inr (by simp))).1
  have hf : f ∈ F x := by
    have hface := (axisColumnDot_mem 2 τ b hτ {z} z (by simp)).1
    have hcols := axisBondColumns_mem_nbhd2 i {axisPlanePoint i x} f.1 (hpos.imp
      (fun he => Set.mem_singleton_iff.mpr (congrArg (axisPlanePoint i) he.symm))
      (fun he => Set.mem_singleton_iff.mpr (congrArg (axisPlanePoint i) he.symm)))
    exact ⟨hface, hcols.1, hcols.2⟩
  let anchored (y : Cube) := ∀ f ∈ F y, ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W
  have back (y : Cube) (hy : Relation.ReflTransGen
      (fun y z => (σ y ≠ τ y) ∧ (σ z ≠ τ z) ∧ interfaceCubeFaceAdjacent y z) c y) :
      anchored y → anchored c := by
    induction hy with
    | refl => exact id
    | @tail y z _ hyz ih =>
      intro hz
      let dot := axisColumnDot i (axisPlanePoint i z) (h (axisPlanePoint i z))
      exact ih (fun g hg' => transport y hyz.1
        (axisColumnDot_mem i τ h hg (Z y) _ (near hyz.2.2)) hg'
        (hz dot (axisColumnDot_mem i τ h hg (Z z) _ (self z))))
  exact back x hreach (fun g hg' => transport x hxd hf hg' hfW)

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The complete outer sorting collar of an anchored change lies in its
pattern lift. The vertical changed interval first reaches a reference
face, and the collar walls connect it to the outer sorting dot
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_outerCollar_in_lift
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ) (root : P.liftSupport)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support) (h₃ : AuxiliarySectorVerticalActive S₀)
    {c : Cube} (hc : IsWCube (P.liftComponent root) c)
    (hd : B.val.history.lower.intermediate c ≠ auxiliaryReference S₀ c) :
    ∀ f ∈ axisReferenceFootprint 0 (auxiliaryReference S₀) (nbhd2 {axisPlanePoint 0 c}),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root := by
  let T := B.val.history.lower.intermediate
  let φ := auxiliaryReference S₀
  have hactive : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 0 ≠ 0 :=
    fun hn => hd (congrFun (B.val.outerStep.1 hn) c)
  have hφ := antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S₀)
  exact lowerCollar_in_lift P root 0
    (axisHeightGraph_of_antitone 2 T (sosBudget_graph_antitone T B.val.history.lower.intermediateHmsos.1)
      (hasFiberEndsTwo_iff.mpr B.val.history.lower.intermediatePeriodic.2))
    (axisHeightGraph_of_antitone 2 φ (hφ 2)
      (hasFiberEndsTwo_iff.mpr (auxiliaryReference_hasVerticalEnds S₀ h₃)))
    (axisHeightGraph_of_antitone 0 φ (hφ 0) (auxiliaryReference_hasFiberEnds S₀ 0 hactive))
    (fun x hx j => hW (auxiliaryNormalizedBlock_stageChange_in_window U s B T (Or.inl rfl)
      x hx (hexTri_mem_projection x j)))
    (fun x hx f hf v hv => hW (auxiliaryNormalizedBlock_outerCollarFace_in_window U s B x hx f hf hv))
    hc hd

/-- The complete inner sorting collar of an anchored change lies in its
pattern lift, including the new faces of the intermediate surface
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_innerCollar_in_lift
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ) (root : P.liftSupport)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support) {c : Cube} (hc : IsWCube (P.liftComponent root) c)
    (hd : B.val.history.lower.finalSurface c ≠ B.val.history.lower.intermediate c) :
    ∀ f ∈ axisReferenceFootprint 1 B.val.history.lower.intermediate (nbhd2 {axisPlanePoint 1 c}),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root := by
  let T := B.val.history.lower.intermediate
  let S := B.val.history.lower.finalSurface
  have hactive : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 1 ≠ 0 :=
    fun hn => hd (congrFun (B.val.innerStep.1 hn) c)
  have support (x : Cube) (hx : S x ≠ T x) (j : Fin 6) : hexTri x j ∈ P.liftSupport := by
    apply hW
    by_cases ht : T x = auxiliaryReference S₀ x
    · exact auxiliaryNormalizedBlock_stageChange_in_window U s B S (Or.inr (Or.inl rfl))
        x (fun he => hx (he.trans ht.symm)) (hexTri_mem_projection x j)
    · exact auxiliaryNormalizedBlock_stageChange_in_window U s B T (Or.inl rfl)
        x ht (hexTri_mem_projection x j)
  exact lowerCollar_in_lift P root 1
    (axisHeightGraph_of_antitone 2 S B.val.history.lower.finalSos
      (hasFiberEndsTwo_iff.mpr B.val.history.lower.finalPeriodic.2))
    (axisHeightGraph_of_antitone 2 T (sosBudget_graph_antitone T B.val.history.lower.intermediateHmsos.1)
      (hasFiberEndsTwo_iff.mpr B.val.history.lower.intermediatePeriodic.2))
    (axisHeightGraph_of_antitone 1 T (sosBudget_hmsos_antitone T B.val.history.lower.intermediateHmsos)
      (B.val.innerStep.2 hactive).2.1)
    support
    (fun x hx f hf v hv => hW (auxiliaryNormalizedBlock_innerCollarFace_in_window U s B x hx f hf hv))
    hc hd

end
end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3CutoffPreparedReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeCutoffSplit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PlaneUpperProjection
import Mathlib.Tactic

/-! # Short-window transport of the native upper BBF address -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- In a short window pinned at `root`, quotient projection determines each
site. Distances are measured in the original lattice coordinates. -/
theorem physicalT3_shortWindow_eq_of_projection_eq
    (T : RGTorusShape) (root x y : Pt)
    (hx : momentumNorm (rgIntegerDisplacement (torusFirstStepModeCoordinates.symm (x - root))) <
      vacuumTreeSystole T / 4)
    (hy : momentumNorm (rgIntegerDisplacement (torusFirstStepModeCoordinates.symm (y - root))) <
      vacuumTreeSystole T / 4)
    (h : (x : Q[T]) = y) : x = y := by
  let d (z : Pt) := torusFirstStepModeCoordinates.symm (z - root)
  let L := finiteVolumeJetShortestLift (rgPeriodLattice T.basis)
  have hx' : L (d x : HexCoord ⧸ rgPeriodLattice T.basis) = d x := by
    apply finiteVolumeJetShortestLift_eq_of_short _ _ (vacuumTreeSystole_spec T).2
    change momentumNorm (rgIntegerDisplacement (d x)) < vacuumTreeSystole T / 4 at hx
    linarith [momentumNorm_nonneg (rgIntegerDisplacement (d x))]
  have hy' : L (d y : HexCoord ⧸ rgPeriodLattice T.basis) = d y := by
    apply finiteVolumeJetShortestLift_eq_of_short _ _ (vacuumTreeSystole_spec T).2
    change momentumNorm (rgIntegerDisplacement (d y)) < vacuumTreeSystole T / 4 at hy
    linarith [momentumNorm_nonneg (rgIntegerDisplacement (d y))]
  have hd : (d x : HexCoord ⧸ rgPeriodLattice T.basis) = d y := by
    apply (torusFirstStepModeQuotientEquiv T).injective
    change (torusFirstStepModeCoordinates (d x) : Q[T]) = torusFirstStepModeCoordinates (d y)
    simp only [d, AddEquiv.apply_symm_apply, QuotientAddGroup.mk_sub, h]
  have hxy := hx'.symm.trans ((congrArg L hd).trans hy')
  have hsub : x - root = y - root := torusFirstStepModeCoordinates.symm.injective hxy
  calc
    x = (x - root) + root := (sub_add_cancel x root).symm
    _ = (y - root) + root := congrArg (fun z => z + root) hsub
    _ = y := sub_add_cancel y root

/-- The finite quotient window is the image of the complete ordered
internal assignments in the given pinned plane window. -/
@[expose] noncomputable def physicalT3ProjectInternalWindow
    (T : RGTorusShape) {q : ℕ} (P : Finset (Fin (q + q) → JetLeg × Pt)) :
    Finset (Fin (q + q) → JetLeg × Q[T]) :=
  P.image (fun z => physicalT3QuotientLeg Γ[T] ∘ z)

/-- Projection of a pinned short window has inverse maps on complete
assignments, preserving order, derivatives and multiplicity. -/
@[expose] noncomputable def physicalT3ShortInternalWindowEquiv
    (T : RGTorusShape) {q : ℕ} (P : Finset (Fin (q + q) → JetLeg × Pt)) (root : Pt)
    (hshort : ∀ z ∈ P, ∀ j,
      momentumNorm (rgIntegerDisplacement
        (torusFirstStepModeCoordinates.symm ((z j).2 - root))) < vacuumTreeSystole T / 4) :
    ↥P ≃ ↥(physicalT3ProjectInternalWindow T P) :=
  Equiv.ofBijective
    (fun z => ⟨physicalT3QuotientLeg Γ[T] ∘ z.val, Finset.mem_image_of_mem _ z.property⟩)
    ⟨fun x y h => by
      apply Subtype.ext
      funext j
      have hj := congrFun (congrArg Subtype.val h) j
      change physicalT3QuotientLeg Γ[T] (x.val j) = physicalT3QuotientLeg Γ[T] (y.val j) at hj
      have hl : (x.val j).1 = (y.val j).1 := congrArg (fun z : JetLeg × Q[T] => z.1) hj
      refine Prod.ext hl ?_
      exact physicalT3_shortWindow_eq_of_projection_eq T root (x.val j).2 (y.val j).2
        (hshort x.val x.property j) (hshort y.val y.property j) (congrArg Prod.snd hj),
      fun y => by
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp y.property
        exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩

/-- Transport the native upper multiplier using the full covariance
matrix on the projected window. Both the selected lines and residual
entries use the same original Wick slots. -/
theorem physicalT3PlaneUpperWindowEquiv_vertexFactor
    (Γ : AddSubgroup (ℤ × ℤ)) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)) {word lifted : SourceWord}
    (hw : word.length = lifted.length)
    {P : Finset (Fin (q + q) → JetLeg × Pt)}
    {N : Finset (Fin (q + q) → JetLeg × (Pt ⧸ Γ))}
    (e : ↥P ≃ ↥N) (he : ∀ z : ↥P, (e z).val = physicalT3QuotientLeg Γ ∘ z.val)
    (g : (JetLeg × (Pt ⧸ Γ)) → (JetLeg × (Pt ⧸ Γ)) → ℂ)
    (v : PhysicalT3ProductionVertex a lifted P) :
    let p := physicalT3PlaneUpperWindowEquiv Γ a hw e v
    let d := physicalT3QuotientProductionEquiv Γ a word N p
    physicalT3CutoffVertexFactor word p.1 p.2.1 * jetKernelOneStepDatumNormalization a *
        renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g d.2.2.1.val)
          p.2.2.2.1.val p.2.2.2.2.val =
      physicalT3PlaneVertexFactor (fun l r => g (physicalT3QuotientLeg Γ l)
        (physicalT3QuotientLeg Γ r)) v := by
  intro p d
  have hd : d = (v.1 ∘ finCongr hw, v.2.1, e v.2.2.1, v.2.2.2) := by
    change (physicalT3QuotientProductionEquiv Γ a word N)
      ((physicalT3QuotientProductionEquiv Γ a word N).symm _) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hcov : jetKernelOneStepCovariance g d.2.2.1.val =
      jetKernelOneStepCovariance
        (fun l r => g (physicalT3QuotientLeg Γ l) (physicalT3QuotientLeg Γ r))
        v.2.2.1.val := by
    rw [hd, he]
    rfl
  have ha : p.1 = v.1 ∘ finCongr hw := congrArg Prod.fst hd
  have hπ : p.2.1 = v.2.1 := congrArg (fun d => d.2.1) hd
  have hh : p.2.2.2 = v.2.2.2 := congrArg (fun d => d.2.2.2) hd
  rw [hcov, ha, hπ, hh, physicalT3CutoffVertexFactor_eq_of_wordLength hw]
  rfl

end TiltedIsing.Impl.RG.Packet3


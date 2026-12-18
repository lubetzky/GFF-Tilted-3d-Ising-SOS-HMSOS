-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumRegularPrincipal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumRegularSum
import Mathlib.Tactic

/-! # Signed image rows of the regular physical vacuum histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

private theorem vacuumSiteImage_pullbackPeriod
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (p q : HexCoord) (c : ℂ)
    (ha : Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖))
    (hs : HasSum (physicalVacuumNativeSiteImage S O j p q) c) :
    Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q (torusFirstStep_periodModeEquiv T γ)‖) ∧
    HasSum (fun γ => physicalVacuumNativeSiteImage S O j p q (torusFirstStep_periodModeEquiv T γ)) c := by
  let E := (torusFirstStep_periodModeEquiv T).toEquiv
  exact ⟨E.summable_iff.mpr ha,E.hasSum_iff.mpr hs⟩

/-- The regular contribution of one allocated physical vacuum history
minus the sum of its planar fibre is the sum of its signed lifted changes.
Periodization is the only covariance input. The complete planar endpoint
and selected lines have already been lifted. In this class the surviving
change rows are marked residual entries. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumRegularHistory_hasSum_of_periodization
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (j : Fin 2)
    (himage : ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    {E : Finset CoefficientRgEdge} {k m : ℕ}
    (i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0)
    (hreg : VacuumRegularInputs D i.1)
    (e : Fin (m+1) → E) (owner : Fin (m+1) → Fin (k+1)) :
    let Γ := rgPeriodLattice T.basis
    let amp v (X : CoefficientRgFiniteSource E) :=
      physicalTorusOuterAmplitude D β ξ hT cut G.twist (torusFirstStepProjectSources T E X) (i.1 v)
    let dir (j : Fin (m+1)) : CoefficientRgFiniteSource E := Pi.single (e j) 1
    let allocated v := sourceDirectionalDerivative (sourceAllocatedDirections owner dir v) (amp v) 0
    (∏ v, allocated v) ≠ 0 →
    let word := physicalTorusOuterWords i.1
    let slot := firstTreeInputSlotEnum word
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let history := i.2.2.2.1.val
    let q := firstTreeRoleCount role .fastBlack
    ∃ (P : Fin (k+1) → TorusFirstTreesPlanarInput)
      (hi : ∀ v, Set.InjOn (quotientHex Γ) ((P v).support : Set HexVertex))
      (a : Fin (m+1) → CoefficientRgEdge)
      (ha : ∀ l, (a l).2 = (e l).val.2 ∧ (a l).1 - (e l).val.1 ∈ Γ)
      (x : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord),
      (∀ v, (i.1 v).map id Subtype.val = (P v).project T (hi v)) ∧
      (∀ v p, P v = .inl p →
        (rgPlanarPatternSize p : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)) ∧
      (∀ l, torusFirstStepSourceEdge (a l) ∈ (P (owner l)).edges) ∧
      let U := VacuumSourceLifts Γ owner (fun l => ⟨(a l).1 - (e l).val.1,(ha l).2⟩)
      let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
        (Prod.fst ∘ label ∘ bs) (Prod.fst ∘ label ∘ ws)
      let image (b w : Fin q) (γ : Γ) :=
        physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws w)) (torusFirstStep_periodModeEquiv T γ)
      let L (u : U) : Matrix (Fin q) (Fin q) ℂ := fun b w =>
        image b w (u.val.1 (f.blackVertex b) - u.val.1 (f.whiteVertex w))
      let line (u : U) l := L u (jetKernelOneStepHistoryBlackEmbedding history l)
        (jetKernelOneStepHistoryWhiteEmbedding history l)
      let K := Fin (q-tree.toList.length)
      let J := Fin (k+1) ⊕ Fin tree.toList.length ⊕ ((K × K) × {γ : Γ // γ ≠ 0})
      ∀ (sign : ℂ),
      let row (v : U × J) := vacuumLiftedFirstChange tree f.blackVertex f.whiteVertex history
        sign allocated allocated (line v.1) C image v.1.val.1 v.2
      let planar (u : U) :=
        let P' v := lastModeUVTranslateInput (u.val.1 v).val (P v)
        let x' l := x l + (u.val.1 (slot l).1).val
        let mark (l : Fin (m+1)) : CoefficientRgEdge :=
          ((e l).val.1 + (Fin.cons (α := fun _ => Γ) 0 u.val.2 l).val,(e l).val.2)
        let plan v := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (P' v)
          (sourceAllocatedDirections owner mark v)
        let R := torusFirstStepModeCoordinates
        let K' : Matrix (Fin q) (Fin q) ℂ := fun b w =>
          physicalVacuumNativeLatticeRow S.family S.member O j (R (x' (bs b)) - R (x' (ws w)))
        outerBBFProduct tree f.blackVertex f.whiteVertex history sign plan K'
      Summable (fun v => ‖row v‖) ∧ Summable (fun u => ‖planar u‖) ∧
        HasSum row (outerBBFProduct tree f.blackVertex f.whiteVertex history sign allocated C -
          ∑' u, planar u) := by
  intro Γ amp dir allocated hn word slot label role f bs ws tree history q
  obtain ⟨P,hi,a,ha,x,hproj,hs,hm,hPrincipal⟩ :=
    physicalVacuumRegularPrincipal_eq_allocatedPlanar D β hβ ξ hξ hT cut hy₀ hy₁ hy₂
      S O i hreg e owner hn
  refine ⟨P,hi,a,ha,x,hproj,hs,hm,?_⟩
  intro U C image L line K J sign row planar
  let u₀ : U := (vacuumSourceLifts_equiv (Γ := Γ) tree i.2.2.1.property
    (f.blackVertex ∘ jetKernelOneStepHistoryBlackEmbedding history) owner
    (fun l => ⟨(a l).1 - (e l).val.1,(ha l).2⟩)).symm 0
  -- Shift the reference positions back from any complete legal lift
  -- to read the quotient labels of the original history.
  have hx (l : Fin (Fintype.card (FirstTreeInputSlot word))) :
      (x l : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T (label l).1 := by
    have h := ((hPrincipal u₀).1 l).1
    change ((x l + (u₀.val.1 (slot l).1).val : HexCoord) : HexCoord ⧸ Γ) = _ at h
    have hq : ((x l + (u₀.val.1 (slot l).1).val : HexCoord) : HexCoord ⧸ Γ) =
        (x l : HexCoord ⧸ Γ) := QuotientAddGroup.eq_iff_sub_mem.mpr (by
          change x l + (u₀.val.1 (slot l).1).val - x l ∈ Γ
          simp [(u₀.val.1 (slot l).1).property])
    exact hq.symm.trans h
  have hcov (b w : Fin q) : Summable (fun γ => ‖image b w γ‖) ∧ HasSum (image b w) (C b w) := by
    have h := himage (x (bs b)) (x (ws w)) (label (bs b)).1 (label (ws w)).1
      (hx (bs b)) (hx (ws w))
    exact vacuumSiteImage_pullbackPeriod S O j (x (bs b)) (x (ws w)) (C b w) h.1 h.2
  have hc : ContractionHistoryCompatible tree.toList f.blackVertex f.whiteVertex history := by
    have hh : history ∈ compatibleContractionHistories tree.toList f.blackVertex f.whiteVertex :=
      i.2.2.2.1.property
    unfold compatibleContractionHistories at hh
    exact (Finset.mem_filter.mp hh).2
  have h := vacuumLiftedResidualChanges_hasSum_of_images tree i.2.2.1.property
    f.blackVertex f.whiteVertex history hc owner (fun l => ⟨(a l).1 - (e l).val.1,(ha l).2⟩)
    sign allocated C image (fun b w => (hcov b w).1) (fun b w => (hcov b w).2)
  let P₀ (u : U) := outerBBFProduct tree f.blackVertex f.whiteVertex history sign allocated (L u)
  have he : P₀ = planar := funext fun u => (hPrincipal u).2 j sign
  change Summable (fun v => ‖row v‖) ∧ Summable (fun u => ‖P₀ u‖) ∧
    HasSum row (outerBBFProduct tree f.blackVertex f.whiteVertex history sign allocated C -
      ∑' u, P₀ u) at h
  rwa [he] at h

end TiltedIsing.Impl.RG.Packet3


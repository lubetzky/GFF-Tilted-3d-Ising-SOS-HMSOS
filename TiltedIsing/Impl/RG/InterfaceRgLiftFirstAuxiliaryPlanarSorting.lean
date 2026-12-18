-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarReadout
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarNoBubble
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryAnchoring
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns
import TiltedIsing.Impl.Sos.PositiveBudgetLayerSums
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement

/-! # The three sorting identities on a trivial-stabilizer planar lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem change_column_on_lift {Λ : AddSubgroup HexCoord}
    (P : TorusPartialMatching Λ) (root : P.liftSupport)
    {G : Λ →+ Cube} (i : Fin 3) {σ τ : Cube → Bool}
    (F : Finset (CylAxisDefect G i τ)) (hF : CylAxisDefectFamilySeparated F)
    (hp : σ = combineCylAxisDefectFamily G i τ F hF)
    (hA : ∀ (d : ↥F) (r : Square), r ∈ cylAxisSupportLift G i d.val.support →
      ∃ root' : P.liftSupport,
        (∀ f ∈ cylLiftFirstComponentFaces G i τ d.val.support r,
          ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root') ∧
        (∀ c, axisPlanePoint i c ∈ cylLiftedSupportComponent G i d.val.support r →
          σ c ≠ τ c → IsWCube (P.liftComponent root') c))
    {x y : Cube} (hx : IsWCube (P.liftComponent root) x) (hx' : σ x ≠ τ x)
    (hy : axisPlanePoint i y = axisPlanePoint i x) (hy' : σ y ≠ τ y) :
    IsWCube (P.liftComponent root) y := by
  obtain ⟨d, hd, hs⟩ := cyl_patch_changed_spin_support F hF x (hp ▸ hx')
  obtain ⟨r, _, hc⟩ := hA ⟨d, hd⟩ (axisPlanePoint i x) hs
  have hx'W := hc x ⟨hs, .refl⟩ hx'
  have hcW := hc y (hy.symm ▸ (show axisPlanePoint i x ∈
    cylLiftedSupportComponent G i d.support (axisPlanePoint i x) from ⟨hs, .refl⟩)) hy'
  exact fun j => ⟨(hcW j).1, (hx 0).2.trans ((hx'W 0).2.symm.trans (hcW j).2)⟩

private theorem planarSort_of_anchoredColumns {W : Set HexVertex} (i : Fin 3)
    (σ τ σ' τ' : Cube → Bool)
    (src : (∃ c, σ c ≠ τ c) → HasFiberEnds i τ ∧ AntitoneIn i τ ∧ tetris i σ = τ)
    (dstEnds : HasFiberEnds i τ') (dstMono : AntitoneIn i τ')
    (copySource : ∀ c, MeetsW W c → σ' c = σ c)
    (copyRef : ∀ c, MeetsW W c → τ' c = τ c)
    (dstChange : ∀ c, σ' c ≠ τ' c → IsWCube W c)
    (full : ∀ x, IsWCube W x → σ x ≠ τ x →
      ∀ y, axisPlanePoint i y = axisPlanePoint i x → σ y ≠ τ y → IsWCube W y)
    (collar : ∀ x, IsWCube W x → σ x ≠ τ x →
      ∀ f ∈ axisReferenceFootprint i τ (nbhd2 {axisPlanePoint i x}),
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) :
    tetris i σ' = τ' := by
  funext x
  have col (z : ℤ) : axisPlanePoint i (setCubeCoord x i z) = axisPlanePoint i x := by
    fin_cases i <;> rfl
  by_cases changed : ∃ z : ℤ, σ' (setCubeCoord x i z) ≠ τ' (setCubeCoord x i z)
  · obtain ⟨z, hz⟩ := changed
    let c := setCubeCoord x i z
    have hw : IsWCube W c := dstChange c hz
    have hc : σ c ≠ τ c := by
      rw [← copySource c ⟨0, hw 0⟩, ← copyRef c ⟨0, hw 0⟩]
      exact hz
    obtain ⟨ends, mono, sort⟩ := src ⟨c, hc⟩
    let H (s : Square) := charge (axisDefectSupport.axisFiber i τ s)
    have hg : AxisHeightGraph i τ H := axisHeightGraph_of_antitone i τ mono ends
    have mem : axisPlanePoint i c ∈ nbhd2 ({axisPlanePoint i c} : Set Square) :=
      mem_nbhd2_of_sqStarDist_le (a := axisPlanePoint i c) (by simp) (by simp [sqStarDist_eq_supDist])
    have dot := collar c hw hc _ (axisColumnDot_mem i τ H hg _ _ mem)
    have read := anchoredColumn_eq (t := 0) i (axisPlanePoint i c) hg dstMono
      (fun y hy => by simpa only [add_zero] using copyRef y hy) dot
    have column (y : Cube) (hy : axisPlanePoint i y = axisPlanePoint i c) : τ' y = τ y := by
      have h := read (cubeCoord y i)
      have hy' : axisColumnCube i (axisPlanePoint i c) (cubeCoord y i) = y := by
        rw [← hy]
        fin_cases i <;> rcases y with ⟨u, v, w⟩ <;> rfl
      rwa [add_zero, hy'] at h
    have eqFiber : fiber i σ' x = fiber i σ x := by
      funext k
      let y := setCubeCoord x i k
      have hy : axisPlanePoint i y = axisPlanePoint i c := (col k).trans (col z).symm
      change σ' y = σ y
      by_cases h : σ y = τ y
      · have hh : σ' y = τ' y := by
          by_contra hn
          have hw' := dstChange y hn
          exact hn ((copySource y ⟨0, hw' 0⟩).trans (h.trans (copyRef y ⟨0, hw' 0⟩).symm))
        exact hh.trans ((column y hy).trans h.symm)
      · exact copySource y ⟨0, full c hw hc y hy h 0⟩
    change sorted (fiber i σ' x) (cubeCoord x i) = τ' x
    rw [eqFiber]
    change tetris i σ x = _
    rw [sort]
    exact (column x (col z).symm).symm
  · have eqFiber : fiber i σ' x = fiber i τ' x := by
      funext z
      exact not_ne_iff.mp (fun h => changed ⟨z, h⟩)
    change sorted (fiber i σ' x) (cubeCoord x i) = _
    rw [eqFiber]
    exact congrFun (tetris_eq_self_of_antitone i τ' dstEnds dstMono) x

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). A normalized
-- history window contained in a connected pattern with trivial stabilizer
-- has actual finite planar stage states. Their spins agree on the chosen
-- lift and all three source sorting identities hold on the plane.
theorem auxiliaryLiftFirst_planarStageTrace_sorts
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport) :
    ∃ (φ : PlanarFootprintReference) (T F I : SosFinitePlanarState φ.spin),
      (∀ c, MeetsW (P.liftComponent root) c →
        φ.spin c = auxiliaryReference S c ∧ T.val c = X.history.lower.intermediate c ∧
        F.val c = X.history.lower.finalSurface c ∧ I.val c = X.history.interface c) ∧
      SosLocalHistorySpinConstraints φ.spin T.val F.val ∧ tetris 2 I.val = F.val ∧ PlaneNoBubble I.val := by
  obtain ⟨φ, hφ, lift⟩ := auxiliaryLiftFirst_planarStageTrace X h₃ P hP root htrivial hW
  obtain ⟨T, hT, eT, sT⟩ := lift X.history.lower.intermediate (Or.inl rfl)
  obtain ⟨F, hF, eF, sF⟩ := lift X.history.lower.finalSurface (Or.inr (Or.inl rfl))
  obtain ⟨I, hI, eI, sI⟩ := lift X.history.interface (Or.inr (Or.inr rfl))
  let H := X.history.lower
  let W := P.liftComponent root
  have support (τ : Cube → Bool) (σ : Cube → Bool)
      (h : {c | τ c ≠ φ.spin c} = {c | IsWCube W c ∧ σ c ≠ auxiliaryReference S c})
      (c : Cube) (hc : τ c ≠ φ.spin c) : IsWCube W c := by
    have ht : c ∈ {c | τ c ≠ φ.spin c} := hc
    rw [h] at ht
    exact ht.1
  have dstChange (σ τ : Cube → Bool)
      (hσ : ∀ c, σ c ≠ φ.spin c → IsWCube W c)
      (hτ : ∀ c, τ c ≠ φ.spin c → IsWCube W c)
      (c : Cube) (hc : σ c ≠ τ c) : IsWCube W c := by
    by_cases h : σ c = φ.spin c
    · exact hτ c (fun e => hc (h.trans e.symm))
    · exact hσ c h
  have aT₁ := auxiliaryLiftFirstPlanarStage_antitone φ H.intermediate T.val hT (support _ _ sT)
    1 (sosBudget_hmsos_antitone H.intermediate H.intermediateHmsos)
  have aT₂ := auxiliaryLiftFirstPlanarStage_antitone φ H.intermediate T.val hT (support _ _ sT)
    2 (sosBudget_graph_antitone H.intermediate H.intermediateHmsos.1)
  have aF₂ := auxiliaryLiftFirstPlanarStage_antitone φ H.finalSurface F.val hF (support _ _ sF) 2 H.finalSos
  have original₀ (h : ∃ c, H.intermediate c ≠ auxiliaryReference S c) :
      HasFiberEnds 0 (auxiliaryReference S) ∧ AntitoneIn 0 (auxiliaryReference S) ∧
        tetris 0 H.intermediate = auxiliaryReference S := by
    obtain ⟨c, hc⟩ := h
    have hz : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 :=
      fun e => hc (congrFun (X.outerStep.1 e) c)
    exact ⟨auxiliaryReference_hasFiberEnds S 0 hz,
      antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 0, (X.outerStep.2 hz).1⟩
  have original₁ (h : ∃ c, H.finalSurface c ≠ H.intermediate c) :
      HasFiberEnds 1 H.intermediate ∧ AntitoneIn 1 H.intermediate ∧
        tetris 1 H.finalSurface = H.intermediate := by
    obtain ⟨c, hc⟩ := h
    have hz : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 :=
      fun e => hc (congrFun (X.innerStep.1 e) c)
    exact ⟨(X.innerStep.2 hz).2.1, sosBudget_hmsos_antitone H.intermediate H.intermediateHmsos,
      (X.innerStep.2 hz).1⟩
  have outer (d : ↥H.outerDefects) (r : Square) (hr : r ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 0 d.val.support) :=
    auxiliaryLiftFirst_outer_diagonalComponent X P hW h₃ d hr
  have inner (d : ↥H.innerDefects) (r : Square) (hr : r ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 1 d.val.support) :=
    auxiliaryLiftFirst_inner_diagonalComponent X P hW d hr
  have third (d : ↥X.history.verticalDefects) (r : Square)
      (hr : r ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.val.support) :=
    auxiliaryLiftFirst_third_diagonalComponent X P hW d hr
  refine ⟨φ, T, F, I, fun c hc => ⟨hφ c hc, hT c hc, hF c hc, hI c hc⟩,
    ⟨?_, ?_, aT₁, aT₂, aF₂⟩, ?_, ?_⟩
  · exact planarSort_of_anchoredColumns 0 _ _ _ _ original₀ (φ.ends 0)
      (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 φ.monotone) 0) hT hφ
      (support _ _ sT)
      (fun _ hx hx' _ hz hz' => change_column_on_lift P root 0 H.outerDefects H.outerSeparated
        H.intermediateIsPatch outer hx hx' hz hz')
      (liftFirstCollar_of_change P root 0 H.outerDefects H.outerSeparated H.intermediateIsPatch outer)
  · exact planarSort_of_anchoredColumns 1 _ _ _ _ original₁ (eT 1) aT₁ hF hT
      (dstChange _ _ (support _ _ sF) (support _ _ sT))
      (fun _ hx hx' _ hz hz' => change_column_on_lift P root 1 H.innerDefects H.innerSeparated
        H.finalIsPatch inner hx hx' hz hz')
      (liftFirstCollar_of_change P root 1 H.innerDefects H.innerSeparated H.finalIsPatch inner)
  · exact planarSort_of_anchoredColumns 2 _ _ _ _
      (fun _ => ⟨hasFiberEndsTwo_iff.mpr H.finalPeriodic.2, H.finalSos, X.history.verticalTetris⟩)
      (eF 2) aF₂ hI hF (dstChange _ _ (support _ _ sI) (support _ _ sF))
      (fun _ hx hx' _ hz hz' => change_column_on_lift P root 2 X.history.verticalDefects
        X.history.verticalSeparated X.history.interfaceIsPatch third hx hx' hz hz')
      (liftFirstCollar_of_change P root 2 X.history.verticalDefects X.history.verticalSeparated
        X.history.interfaceIsPatch third)

  · exact auxiliaryLiftFirst_planarThird_noBubble_of_trace X P root hW F.val I.val hF hI
      (dstChange _ _ (support _ _ sI) (support _ _ sF)) aF₂ (hasFiberEndsTwo_iff.mp (eI 2))

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The finite states satisfying all three sortings are the same states
-- whose relative support consists of exactly the chosen representatives.
theorem auxiliaryLiftFirst_planarStageTrace_sorts_of_reference_agreement
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) :
    ∃ T F I : SosFinitePlanarState φ.spin,
      (∀ c, MeetsW (P.liftComponent root) c →
        φ.spin c = auxiliaryReference S c ∧ T.val c = X.history.lower.intermediate c ∧
        F.val c = X.history.lower.finalSurface c ∧ I.val c = X.history.interface c) ∧
      {c | T.val c ≠ φ.spin c} =
        {c | IsWCube (P.liftComponent root) c ∧ X.history.lower.intermediate c ≠ auxiliaryReference S c} ∧
      {c | F.val c ≠ φ.spin c} =
        {c | IsWCube (P.liftComponent root) c ∧ X.history.lower.finalSurface c ≠ auxiliaryReference S c} ∧
      {c | I.val c ≠ φ.spin c} =
        {c | IsWCube (P.liftComponent root) c ∧ X.history.interface c ≠ auxiliaryReference S c} ∧
      SosLocalHistorySpinConstraints φ.spin T.val F.val ∧ tetris 2 I.val = F.val ∧ PlaneNoBubble I.val := by
  let lift := auxiliaryLiftFirst_planarStageTrace_of_reference_agreement X h₃ P hP root htrivial hW φ hφ
  obtain ⟨T, hT, eT, sT⟩ := lift X.history.lower.intermediate (Or.inl rfl)
  obtain ⟨F, hF, eF, sF⟩ := lift X.history.lower.finalSurface (Or.inr (Or.inl rfl))
  obtain ⟨I, hI, eI, sI⟩ := lift X.history.interface (Or.inr (Or.inr rfl))
  let H := X.history.lower
  let W := P.liftComponent root
  have support (τ : Cube → Bool) (σ : Cube → Bool)
      (h : {c | τ c ≠ φ.spin c} = {c | IsWCube W c ∧ σ c ≠ auxiliaryReference S c})
      (c : Cube) (hc : τ c ≠ φ.spin c) : IsWCube W c := by
    have ht : c ∈ {c | τ c ≠ φ.spin c} := hc
    rw [h] at ht
    exact ht.1
  have dstChange (σ τ : Cube → Bool)
      (hσ : ∀ c, σ c ≠ φ.spin c → IsWCube W c)
      (hτ : ∀ c, τ c ≠ φ.spin c → IsWCube W c)
      (c : Cube) (hc : σ c ≠ τ c) : IsWCube W c := by
    by_cases h : σ c = φ.spin c
    · exact hτ c (fun e => hc (h.trans e.symm))
    · exact hσ c h
  have aT₁ := auxiliaryLiftFirstPlanarStage_antitone φ H.intermediate T.val hT (support _ _ sT)
    1 (sosBudget_hmsos_antitone H.intermediate H.intermediateHmsos)
  have aT₂ := auxiliaryLiftFirstPlanarStage_antitone φ H.intermediate T.val hT (support _ _ sT)
    2 (sosBudget_graph_antitone H.intermediate H.intermediateHmsos.1)
  have aF₂ := auxiliaryLiftFirstPlanarStage_antitone φ H.finalSurface F.val hF (support _ _ sF) 2 H.finalSos
  have original₀ (h : ∃ c, H.intermediate c ≠ auxiliaryReference S c) :
      HasFiberEnds 0 (auxiliaryReference S) ∧ AntitoneIn 0 (auxiliaryReference S) ∧
        tetris 0 H.intermediate = auxiliaryReference S := by
    obtain ⟨c, hc⟩ := h
    have hz : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 :=
      fun e => hc (congrFun (X.outerStep.1 e) c)
    exact ⟨auxiliaryReference_hasFiberEnds S 0 hz,
      antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 0, (X.outerStep.2 hz).1⟩
  have original₁ (h : ∃ c, H.finalSurface c ≠ H.intermediate c) :
      HasFiberEnds 1 H.intermediate ∧ AntitoneIn 1 H.intermediate ∧
        tetris 1 H.finalSurface = H.intermediate := by
    obtain ⟨c, hc⟩ := h
    have hz : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 :=
      fun e => hc (congrFun (X.innerStep.1 e) c)
    exact ⟨(X.innerStep.2 hz).2.1, sosBudget_hmsos_antitone H.intermediate H.intermediateHmsos,
      (X.innerStep.2 hz).1⟩
  have outer (d : ↥H.outerDefects) (r : Square) (hr : r ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 0 d.val.support) :=
    auxiliaryLiftFirst_outer_diagonalComponent X P hW h₃ d hr
  have inner (d : ↥H.innerDefects) (r : Square) (hr : r ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 1 d.val.support) :=
    auxiliaryLiftFirst_inner_diagonalComponent X P hW d hr
  have third (d : ↥X.history.verticalDefects) (r : Square)
      (hr : r ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.val.support) :=
    auxiliaryLiftFirst_third_diagonalComponent X P hW d hr
  refine ⟨T, F, I, fun c hc => ⟨hφ c hc, hT c hc, hF c hc, hI c hc⟩,
    sT, sF, sI, ⟨?_, ?_, aT₁, aT₂, aF₂⟩, ?_, ?_⟩
  · exact planarSort_of_anchoredColumns 0 _ _ _ _ original₀ (φ.ends 0)
      (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 φ.monotone) 0) hT hφ
      (support _ _ sT)
      (fun _ hx hx' _ hz hz' => change_column_on_lift P root 0 H.outerDefects H.outerSeparated
        H.intermediateIsPatch outer hx hx' hz hz')
      (liftFirstCollar_of_change P root 0 H.outerDefects H.outerSeparated H.intermediateIsPatch outer)
  · exact planarSort_of_anchoredColumns 1 _ _ _ _ original₁ (eT 1) aT₁ hF hT
      (dstChange _ _ (support _ _ sF) (support _ _ sT))
      (fun _ hx hx' _ hz hz' => change_column_on_lift P root 1 H.innerDefects H.innerSeparated
        H.finalIsPatch inner hx hx' hz hz')
      (liftFirstCollar_of_change P root 1 H.innerDefects H.innerSeparated H.finalIsPatch inner)
  · exact planarSort_of_anchoredColumns 2 _ _ _ _
      (fun _ => ⟨hasFiberEndsTwo_iff.mpr H.finalPeriodic.2, H.finalSos, X.history.verticalTetris⟩)
      (eF 2) aF₂ hI hF (dstChange _ _ (support _ _ sI) (support _ _ sF))
      (fun _ hx hx' _ hz hz' => change_column_on_lift P root 2 X.history.verticalDefects
        X.history.verticalSeparated X.history.interfaceIsPatch third hx hx' hz hz')
      (liftFirstCollar_of_change P root 2 X.history.verticalDefects X.history.verticalSeparated
        X.history.interfaceIsPatch third)

  · exact auxiliaryLiftFirst_planarThird_noBubble_of_trace X P root hW F.val I.val hF hI
      (dstChange _ _ (support _ _ sI) (support _ _ sF)) aF₂ (hasFiberEndsTwo_iff.mp (eI 2))

end
end TiltedIsing.Impl.RG

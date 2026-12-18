-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceHistoryExtraction

/-! # Physical matching fibers and complete interface histories

The converse direction of the three-stage factorization in
§3.3.3 [`sec:interface-components`], with the physical root carried through
the translate-then-reroot equivalence of the proof of Proposition 6.19 [`prop:physical-interface-law`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

private theorem physicalInterfaceCompleteHistory_spin_translate
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (v : Cube)
    (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :
    interfaceQuotientSpin
      (physicalInterfaceCubeTranslateAction v I).periodicSurface
      (q + QuotientAddGroup.mk v) = interfaceQuotientSpin I.periodicSurface q := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [← QuotientAddGroup.mk_add, interfaceQuotientSpin_mk, interfaceQuotientSpin_mk]
  simp [physicalInterfaceCubeTranslateAction_val, physicalInterfaceCubeTranslate,
    UnboundedBubbleFreeInterface.periodicSurface, sub_add_cancel]

private theorem physicalInterfaceCompleteHistory_faces_translate
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (v : Cube) :
    interfaceQuotientBondFaces (physicalInterfaceCubeTranslateAction v I).periodicSurface =
      (fun b : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3 =>
        (b.1 + QuotientAddGroup.mk v, b.2)) '' interfaceQuotientBondFaces I.periodicSurface := by
  let qv : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) :=
    QuotientAddGroup.mk v
  let f : (PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) →
      (PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :=
    fun b => (b.1 + qv, b.2)
  ext b
  rcases b with ⟨q, i⟩
  change (interfaceQuotientSpin (physicalInterfaceCubeTranslateAction v I).periodicSurface q ≠
      interfaceQuotientSpin (physicalInterfaceCubeTranslateAction v I).periodicSurface
        (q + interfaceQuotientSteps i)) ↔
      ∃ b ∈ interfaceQuotientBondFaces I.periodicSurface, f b = (q, i)
  constructor
  · intro hb
    refine ⟨(q - qv, i), ?_, ?_⟩
    · change interfaceQuotientSpin I.periodicSurface (q - qv) ≠
        interfaceQuotientSpin I.periodicSurface ((q - qv) + interfaceQuotientSteps i)
      have hq : q = (q - qv) + qv := by simp
      have hqi : q + interfaceQuotientSteps i =
          ((q - qv) + interfaceQuotientSteps i) + qv := by abel
      have hs₁ : interfaceQuotientSpin
          (physicalInterfaceCubeTranslateAction v I).periodicSurface q =
          interfaceQuotientSpin I.periodicSurface (q-qv) := by
        calc
          _ = interfaceQuotientSpin
              (physicalInterfaceCubeTranslateAction v I).periodicSurface ((q-qv)+qv) :=
            congrArg _ hq
          _ = _ := physicalInterfaceCompleteHistory_spin_translate I v (q-qv)
      have hs₂ : interfaceQuotientSpin
          (physicalInterfaceCubeTranslateAction v I).periodicSurface
            (q + interfaceQuotientSteps i) =
          interfaceQuotientSpin I.periodicSurface ((q-qv)+interfaceQuotientSteps i) := by
        calc
          _ = interfaceQuotientSpin
              (physicalInterfaceCubeTranslateAction v I).periodicSurface
                (((q-qv)+interfaceQuotientSteps i)+qv) := congrArg _ hqi
          _ = _ := physicalInterfaceCompleteHistory_spin_translate I v
            ((q-qv)+interfaceQuotientSteps i)
      rw [hs₁, hs₂] at hb
      exact hb
    · apply Prod.ext
      · change (q - qv) + qv = q
        simp [qv]
      · rfl
  · rintro ⟨b, hb, himage⟩
    rcases b with ⟨q₀, i₀⟩
    have hq : q₀ + qv = q := congrArg Prod.fst himage
    have hi : i₀ = i := congrArg Prod.snd himage
    rw [← hq, ← hi]
    change interfaceQuotientSpin (physicalInterfaceCubeTranslateAction v I).periodicSurface
        (q₀+qv) ≠
      interfaceQuotientSpin (physicalInterfaceCubeTranslateAction v I).periodicSurface
        (q₀+qv+interfaceQuotientSteps i₀)
    have hs₁ := physicalInterfaceCompleteHistory_spin_translate I v q₀
    have hstep : q₀+qv+interfaceQuotientSteps i₀ =
        (q₀+interfaceQuotientSteps i₀)+qv := by abel
    have hs₂ := physicalInterfaceCompleteHistory_spin_translate I v
      (q₀+interfaceQuotientSteps i₀)
    rw [hs₁,hstep,hs₂]
    exact hb

private theorem physicalInterfaceCompleteHistory_energy_translate
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (v : Cube) :
    TiltedIsing.isingEnergy n (physicalInterfaceCubeTranslateAction v I).1 =
      TiltedIsing.isingEnergy n I.1 := by
  have hσ := interfaceQuotientBondFaces_finite_area I.periodicSurface
  have hτ := interfaceQuotientBondFaces_finite_area
    (physicalInterfaceCubeTranslateAction v I).periodicSurface
  have hinj : Function.Injective
      (fun b : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3 =>
        (b.1 + QuotientAddGroup.mk v,b.2)) := by
    intro b c h
    have hq := congrArg Prod.fst h
    have hi := congrArg Prod.snd h
    exact Prod.ext (add_right_cancel hq) hi
  calc
    TiltedIsing.isingEnergy n (physicalInterfaceCubeTranslateAction v I).1 =
        (interfaceQuotientBondFaces
          (physicalInterfaceCubeTranslateAction v I).periodicSurface).ncard := by
      simpa only [UnboundedBubbleFreeInterface.periodicSurface] using hτ.2.symm
    _ = (interfaceQuotientBondFaces I.periodicSurface).ncard := by
      rw [physicalInterfaceCompleteHistory_faces_translate]
      exact Set.ncard_image_of_injective _ hinj
    _ = TiltedIsing.isingEnergy n I.1 := by
      simpa only [UnboundedBubbleFreeInterface.periodicSurface] using hσ.2

/-- The actual direction-two sorting image is the graph of its column height.
This is the intermediate identity used in the source's local decoding step,
§3.3.3 [`sec:interface-components`]. -/
theorem physicalInterfaceThirdStage_eq_sosSpin_height
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    tetris 2 I.1 = sosSpin (physicalInterfaceThirdStageHeight I) := by
  let H := physicalInterfaceThirdStageHeight I
  obtain ⟨K,hK,_⟩ := I.2
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K I.1 hK 2
  have hgraph := tetris_vertical_graph I.1 hends
  funext c
  rcases c with ⟨x,y,z⟩
  exact hgraph (x,y) z

/-- Decode a physical matching-history point into its complete three-stage
history. The third-stage defects are the connected components of the projected
disagreement support, patched columnwise. -/
def physicalInterfaceMatchingHistoryToComplete
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (A : PhysicalInterfaceMatchingHistoryFiber M) :
    CompleteInterfaceHistory n Θ₁ Θ₂ (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M) := by
  let S := A.1
  let I := A.2.1
  let hheight : physicalInterfaceThirdStageHeight I = S.1.1 :=
    congrArg (fun C : PhysicalSosHeightClass n Θ₁ Θ₂ => C.1) A.2.2
  let L := (sosPhysicalMatchingFiberHistoryEquiv M).symm S
  have hfinal : L.finalSurface = sosSpin (physicalInterfaceThirdStageHeight I) := by
    calc
      L.finalSurface = occupiedCubeConfiguration
          (sosPhysicalMatchingFiberOfHistory M L).1.1 :=
        (sosPhysicalMatchingFiberOfHistory_spins M L).1.symm
      _ = occupiedCubeConfiguration S.1.1 := by
        have heq : sosPhysicalMatchingFiberOfHistory M L = S := by
          change (sosPhysicalMatchingFiberHistoryEquiv M)
            ((sosPhysicalMatchingFiberHistoryEquiv M).symm S) = S
          exact (sosPhysicalMatchingFiberHistoryEquiv M).apply_symm_apply S
        exact congrArg (fun C : PhysicalSosMatchingFiber n Θ₁ Θ₂ M =>
          occupiedCubeConfiguration C.1.1) heq
      _ = sosSpin (physicalInterfaceThirdStageHeight I) := by
        rw [← hheight]
        rfl
  let KI := Classical.choose I.2
  have hIconfig : I.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ KI :=
    (Classical.choose_spec I.2).1
  have hIbubble : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ KI I.1 :=
    (Classical.choose_spec I.2).2
  have hIstage : tetris 2 I.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ KI :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ KI I.1 hIconfig 2
  have hsort : tetris 2 I.1 = L.finalSurface := by
    calc
      tetris 2 I.1 = sosSpin (physicalInterfaceThirdStageHeight I) :=
        physicalInterfaceThirdStage_eq_sosSpin_height I
      _ = L.finalSurface := hfinal.symm
  have hbase : L.finalSurface ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ KI := by
    rw [← hsort]
    exact hIstage
  have hfix : tetris 2 L.finalSurface = L.finalSurface := by
    exact tetris_eq_self_of_antitone 2 L.finalSurface
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ KI L.finalSurface hbase 2) L.finalSos
  have hfamily := physicalInterfaceVerticalDefectFamily_exists
    (hτ := hfinal)
    (hbase := hbase)
    (hσ := hIconfig)
    (hBubble := hIbubble)
    (hfix := hfix)
    (hsort := hsort)
  let F := Classical.choose hfamily
  let hF := Classical.choose (Classical.choose_spec hfamily)
  have hFspec := Classical.choose_spec (Classical.choose_spec hfamily)
  let hne := hFspec.1
  let hpatch := hFspec.2
  exact {
    lower := L
    verticalDefects := F
    verticalNonempty := hne
    verticalSeparated := hF
    interface := I.1
    interfaceAdmissible := I.2
    interfaceIsPatch := hpatch
    verticalTetris := hsort
  }

theorem physicalInterfaceCompleteHistory_eq_of_core_fields
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hL : X.lower = Y.lower)
    (hF : HEq X.verticalDefects Y.verticalDefects)
    (hI : X.interface = Y.interface) : X = Y := by
  cases X with
  | mk lower F hne hsep interface hadm hpatch hT =>
    cases Y with
    | mk lower' G hne' hsep' interface' hadm' hpatch' hT' =>
      dsimp at hL hF hI
      subst lower'
      have hFG : F = G := eq_of_heq hF
      subst G
      subst interface'
      rfl

/-- Read the matched height and interface back from an actual complete
history. Its vertical sorting identity supplies the history-fiber condition. -/
def completeHistoryToPhysicalInterfaceMatchingHistory
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)) :
    PhysicalInterfaceMatchingHistoryFiber M := by
  let S := sosPhysicalMatchingFiberOfHistory M X.lower
  let I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ :=
    ⟨X.interface, X.interfaceAdmissible⟩
  have hheight : physicalInterfaceThirdStageHeight I = S.1.1 := by
    change TiltedIsing.columnHeight (tetris 2 X.interface) =
      TiltedIsing.columnHeight X.lower.finalSurface
    exact congrArg TiltedIsing.columnHeight X.verticalTetris
  exact ⟨S, I, Subtype.ext hheight⟩

/-- The physical matching-history carrier and the complete three-stage
history carrier are equivalent. -/
def physicalInterfaceCompleteHistoryEquiv
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    PhysicalInterfaceMatchingHistoryFiber M ≃
      CompleteInterfaceHistory n Θ₁ Θ₂ (sosPhysicalImageReference M)
        (sosPhysicalImageReference_monotone M) := by
  let f := physicalInterfaceMatchingHistoryToComplete M
  let g := completeHistoryToPhysicalInterfaceMatchingHistory M
  refine {
    toFun := f
    invFun := g
    left_inv := ?_
    right_inv := ?_ }
  · intro A
    cases A with
    | mk S J =>
      have hsource : sosPhysicalMatchingFiberOfHistory M
          ((sosPhysicalMatchingFiberHistoryEquiv M).symm S) = S := by
        change (sosPhysicalMatchingFiberHistoryEquiv M)
          ((sosPhysicalMatchingFiberHistoryEquiv M).symm S) = S
        exact (sosPhysicalMatchingFiberHistoryEquiv M).apply_symm_apply S
      have hS : (g (f ⟨S, J⟩)).1 = S := by
        dsimp [f, g, physicalInterfaceMatchingHistoryToComplete,
          completeHistoryToPhysicalInterfaceMatchingHistory]
        exact hsource
      apply Sigma.ext
      · exact hS
      · dsimp [f, g, physicalInterfaceMatchingHistoryToComplete,
          completeHistoryToPhysicalInterfaceMatchingHistory]
        have hclassS :
            (sosPhysicalMatchingFiberOfHistory M
              ((sosPhysicalMatchingFiberHistoryEquiv M).symm S)).1 = S.1 :=
          congrArg Subtype.val hsource
        apply (Subtype.heq_iff_coe_eq (fun x => by rw [hclassS])).2
        rfl
  · intro X
    let Y := f (g X)
    have hL : Y.lower = X.lower := by
      dsimp [Y, f, g, physicalInterfaceMatchingHistoryToComplete,
        completeHistoryToPhysicalInterfaceMatchingHistory]
      exact (sosPhysicalMatchingFiberHistoryEquiv M).symm_apply_apply X.lower
    have hI : Y.interface = X.interface := by
      dsimp [Y, f, g, physicalInterfaceMatchingHistoryToComplete,
        completeHistoryToPhysicalInterfaceMatchingHistory]
    have hF : HEq Y.verticalDefects X.verticalDefects :=
      sosSmallLocality_axisFamily_heq_of_patch_eq
        (congrArg twoStepHistory.finalSurface hL) 2
        Y.verticalDefects X.verticalDefects Y.verticalSeparated X.verticalSeparated
        Y.verticalNonempty X.verticalNonempty
        (Y.interfaceIsPatch.symm.trans (hI.trans X.interfaceIsPatch))
    exact physicalInterfaceCompleteHistory_eq_of_core_fields Y X hL hF hI

theorem physicalInterfaceCompleteHistoryEquiv_excess
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (A : PhysicalInterfaceMatchingHistoryFiber M) :
    (physicalInterfaceCompleteHistoryEquiv M A).excess =
      ((TiltedIsing.isingEnergy n
          (physicalInterfaceCompleteHistoryEquiv M A).interface : ℝ) -
        TiltedIsing.isingEnergy n (sosPhysicalImageReference M).1) := by
  rfl

/-- The actual physical matching fiber is equivalent to the complete histories
over its canonical physical SOS image reference. -/
def physicalInterfaceMatchingFiberCompleteHistoryEquiv
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    InterfaceMatchingFiber M.1 ≃
      CompleteInterfaceHistory n Θ₁ Θ₂ (sosPhysicalImageReference M)
        (sosPhysicalImageReference_monotone M) :=
  (physicalInterfaceMatchingHistoryFiberEquiv M).symm.trans
    (physicalInterfaceCompleteHistoryEquiv M)

/-- The interface in the complete history is the canonical translate of the
input matching-fiber interface. -/
theorem physicalInterfaceMatchingFiberCompleteHistoryEquiv_interface
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (J : InterfaceMatchingFiber M.1) :
    (physicalInterfaceMatchingFiberCompleteHistoryEquiv M J).interface =
      physicalInterfaceCubeTranslateAction
        (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
         diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
         diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2) J.1 := by
  rfl

/-- The full interface-to-history equivalence preserves excess area. -/
theorem physicalInterfaceMatchingFiberCompleteHistoryEquiv_excess
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (J : InterfaceMatchingFiber M.1) :
    (physicalInterfaceMatchingFiberCompleteHistoryEquiv M J).excess =
      (TiltedIsing.isingEnergy n J.1.1 : ℝ) -
        TiltedIsing.isingEnergy n (sosPhysicalImageReference M).1 := by
  rw [CompleteInterfaceHistory.excess,
    physicalInterfaceMatchingFiberCompleteHistoryEquiv_interface]
  rw [physicalInterfaceCompleteHistory_energy_translate]

/-- The actual perturbed atom weight is preserved by the history map; its
interface field differs only by the canonical physical root translation. -/
theorem physicalInterfaceMatchingFiberCompleteHistoryEquiv_weight {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (J : InterfaceMatchingFiber M.1) :
    interfacePerturbedWeight U β hn M.1 M.2 J.1 =
      interfacePerturbedWeight U β hn M.1 M.2
        (⟨(physicalInterfaceMatchingFiberCompleteHistoryEquiv M J).interface,
          (physicalInterfaceMatchingFiberCompleteHistoryEquiv M J).interfaceAdmissible⟩ :
          UnboundedBubbleFreeInterface n Θ₁ Θ₂) := by
  let X := physicalInterfaceMatchingFiberCompleteHistoryEquiv M J
  have hinterface :
      (⟨X.interface, X.interfaceAdmissible⟩ : UnboundedBubbleFreeInterface n Θ₁ Θ₂) =
        physicalInterfaceCubeTranslateAction
          (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
           diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
           diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2) J.1 := by
    apply Subtype.ext
    exact physicalInterfaceMatchingFiberCompleteHistoryEquiv_interface M J
  change interfacePerturbedWeight U β hn M.1 M.2 J.1 =
    interfacePerturbedWeight U β hn M.1 M.2
      (⟨X.interface, X.interfaceAdmissible⟩ : UnboundedBubbleFreeInterface n Θ₁ Θ₂)
  rw [hinterface]
  exact (physicalInterfacePerturbedWeight_cubeTranslate U β hn
    M.1 M.2 J.1
    (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
     diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
     diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2)).symm

/-! **Statement — physical interface/history extraction**
(§3.3 [`sec:interface`]; fiber grouping from
`sec:interface#three-stage-fiber-factorization`; uniqueness from
`thm:interface-gff-complete#unique-third-stage-defect`).

Verbatim Lean statements:

```lean
def physicalInterfaceMatchingFiberCompleteHistoryEquiv
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    InterfaceMatchingFiber M.1 ≃
      CompleteInterfaceHistory n Θ₁ Θ₂ (sosPhysicalImageReference M)
        (sosPhysicalImageReference_monotone M)

theorem physicalInterfaceMatchingFiberCompleteHistoryEquiv_interface
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (J : InterfaceMatchingFiber M.1) :
    (physicalInterfaceMatchingFiberCompleteHistoryEquiv M J).interface =
      physicalInterfaceCubeTranslateAction
        (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
         diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
         diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2) J.1

theorem physicalInterfaceMatchingFiberCompleteHistoryEquiv_excess
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (J : InterfaceMatchingFiber M.1) :
    (physicalInterfaceMatchingFiberCompleteHistoryEquiv M J).excess =
      (TiltedIsing.isingEnergy n J.1.1 : ℝ) -
        TiltedIsing.isingEnergy n (sosPhysicalImageReference M).1

theorem physicalInterfaceMatchingFiberCompleteHistoryEquiv_weight {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (J : InterfaceMatchingFiber M.1) :
    interfacePerturbedWeight U β hn M.1 M.2 J.1 =
      interfacePerturbedWeight U β hn M.1 M.2
        (⟨(physicalInterfaceMatchingFiberCompleteHistoryEquiv M J).interface,
          (physicalInterfaceMatchingFiberCompleteHistoryEquiv M J).interfaceAdmissible⟩ :
          UnboundedBubbleFreeInterface n Θ₁ Θ₂)
```

* Physical matching fiber: the source carrier is `InterfaceMatchingFiber M.1`.
* Intermediate and lower stages: `physicalInterfaceMatchingHistoryToComplete` uses the actual
  `tetris 2` output and the `sosPhysicalMatchingFiberHistoryEquiv` lower history.
* Third-stage family: `physicalInterfaceVerticalDefectFamily_exists` patches the connected
  quotient-star components of the projected disagreement support and reconstructs the interface.
* Surjectivity and injectivity: the two round trips in
  `physicalInterfaceCompleteHistoryEquiv` use the fiber condition and unique third-stage defect
  family, respectively.
* Interface and excess: the final two statements preserve the actual interface up to the canonical
  root translate and identify its area excess with the complete-history excess.
* Perturbed weight: `physicalInterfaceMatchingFiberCompleteHistoryEquiv_weight` preserves the
  source area-plus-contact weight by physical translation invariance.
```
-/

end
end TiltedIsing.Impl.Transfer

end

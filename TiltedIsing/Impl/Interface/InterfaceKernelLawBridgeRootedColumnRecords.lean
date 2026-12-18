-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeRootedColumns
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeColumnShift

/-! # Reference-relative third-stage records

The actual atom pairing of the rooted comparison preserves the third-stage
record at each site when the component and reference cube are aligned
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

private theorem reanchored_columnHeight
    (σ : Cube → Bool) (hσ : HasFiberEnds 2 σ) (J : ℤ) (v : ℤ × ℤ) :
    TiltedIsing.columnHeight (sosMixedLiftTranslateConfiguration J σ) v =
      TiltedIsing.columnHeight σ (v - (J, J)) + J := by
  rw [← charge_column_eq_columnHeight _ v, ← charge_column_eq_columnHeight σ (v - (J, J))]
  exact charge_shift (fiber 2 σ (v.1 - J, v.2 - J, 0)) (hσ _) J

private theorem reanchored_column_record_iff
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (z : @InterfaceProposedGroupHistory n a b φ hφ) (J : ℤ)
    (T : Set HexVertex) (v : ℤ × ℤ) (height : ℤ) (data : InterfaceColumnTransitionData) :
    (blackVertex (interfaceColumnAnchorSite
        (TiltedIsing.columnHeight (sosMixedLiftTranslateReference J φ).1) v) ∈ T ∧
      ∃ e ∈ (z.diagonalTranslate J).history.verticalDefects, v ∈ axisSupportLift 2 e.support ∧
        interfaceColumnTransitionDataOf (fun k => e.configuration (v.1, v.2, k)) height = data) ↔
    (blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) (v - (J, J))) ∈ T ∧
      ∃ e ∈ z.history.verticalDefects, v - (J, J) ∈ axisSupportLift 2 e.support ∧
        interfaceColumnTransitionDataOf (fun k => e.configuration ((v - (J, J)).1, (v - (J, J)).2, k))
          (height - J) = data) := by
  have hh : interfaceColumnAnchorSite
      (TiltedIsing.columnHeight (sosMixedLiftTranslateReference J φ).1) v =
      interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) (v - (J, J)) := by
    have h := reanchored_columnHeight φ.1 ((planarHistory_reference φ hφ).ends 2) J v
    change TiltedIsing.columnHeight (sosMixedLiftTranslateReference J φ).1 v = _ at h
    unfold interfaceColumnAnchorSite
    rw [h]
    apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega
  rw [hh]
  apply and_congr_right
  intro _
  have key (d : AxisTorusDefect n a b 2 z.history.lower.finalSurface) :
      (v ∈ axisSupportLift 2 (sosMixedTranslateAxisDefect J d).support ∧
        interfaceColumnTransitionDataOf (fun k =>
          (sosMixedTranslateAxisDefect J d).configuration (v.1, v.2, k)) height = data) ↔
      (v - (J, J) ∈ axisSupportLift 2 d.support ∧
        interfaceColumnTransitionDataOf (fun k => d.configuration ((v - (J, J)).1, (v - (J, J)).2, k))
          (height - J) = data) := by
    have hs : v ∈ axisSupportLift 2 (sosMixedTranslateAxisDefect J d).support ↔
        v - (J, J) ∈ axisSupportLift 2 d.support := by
      change v ∈ axisSupportLift 2 (sosMixedAxisSupportTranslate 2 J d.support) ↔ _
      rw [axisSupportLift_translate]
      exact mem_sosMixedPlaneSupportTranslate_iff 2 J _ v
    have hr := interfaceColumnTransitionDataOf_shift
      (fun k => d.configuration ((v - (J, J)).1, (v - (J, J)).2, k)) (height - J) J
    rw [sub_add_cancel] at hr
    change interfaceColumnTransitionDataOf (fun k =>
      (sosMixedTranslateAxisDefect J d).configuration (v.1, v.2, k)) height = _ at hr
    rw [hs, hr]
  change (∃ e ∈ sosMixedTranslateAxisDefectFamily J z.history.verticalDefects, _) ↔ _
  constructor
  · rintro ⟨e, he, hd⟩
    obtain ⟨d, hd', rfl⟩ := Finset.mem_map.mp he
    exact ⟨d, hd', (key d).mp hd⟩
  · rintro ⟨d, hd, he⟩
    exact ⟨sosMixedTranslateAxisDefect J d, Finset.mem_map.mpr ⟨d, hd, rfl⟩, (key d).mpr he⟩

/-- The third-stage encoder set agrees on matched groups once the planar
component and reference cube are aligned on an injective patch. -/
theorem interfaceGroupThirdStageSet_eq_of_reanchored_atom_swap
    {n a b n' a' b' : ℕ+}
    {M : RootingVolumeTorusTiling n a b} {M' : RootingVolumeTorusTiling n' a' b'}
    (E : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (E' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (g : InterfaceGroupOf M) (g' : InterfaceGroupOf M')
    (ch : InterfaceHistoryChart n a b) (cha : InterfaceHistoryChart n' a' b') (J : ℤ)
    (F : Set OrientedReferenceFace)
    (hF : F ⊆ orientedReferenceFaces (sosMixedLiftTranslateReference J (interfaceReferenceSurface M')).1)
    (o : DiagonalPoint) (r : ℝ)
    (f : ↥(interfaceGroupAtoms g) ≃ ↥(interfaceGroupAtoms g'))
    (hf : ∀ z, Nonempty (InterfaceAtomChartSwap ch cha F hF o r z.1 ((f z).1.diagonalTranslate J)))
    (Q : Set HexVertex) (x : ℤ × ℤ)
    (hi : Set.InjOn (quotientHex (diagonalLattice n a b)) Q)
    (hi' : Set.InjOn (quotientHex (diagonalLattice n' a' b')) Q)
    (hFQ : projectedFootprintTriangleSupport F ⊆ Q)
    (hc : planarComponent (diagonalLattice n a b) (interfaceGroupTriangles E g) (blackVertex x) =
      planarComponent (diagonalLattice n' a' b') (interfaceGroupTriangles E' g') (blackVertex x))
    (hcomp : planarComponent (diagonalLattice n a b) (interfaceGroupTriangles E g) (blackVertex x) ⊆ Q)
    (href : referenceCube (interfaceReferenceSurface M).1 x =
      referenceCube (interfaceReferenceSurface M').1 x + sosMixedLiftTranslation J) :
    interfaceGroupThirdStageSet E g x = interfaceGroupThirdStageSet E' g' x := by
  let l := referenceCube (interfaceReferenceSurface M).1 x
  let t := referenceCube (interfaceReferenceSurface M').1 x
  have hh : l.2.2 - J = t.2.2 := by
    change (referenceCube (interfaceReferenceSurface M).1 x).2.2 - J = _
    rw [href]
    simp [sosMixedLiftTranslation, t]
  have hbase (v : ℤ × ℤ) :
      v - (l.1, l.2.1) = v - (J, J) - (t.1, t.2.1) := by
    change v - ((referenceCube (interfaceReferenceSurface M).1 x).1,
      (referenceCube (interfaceReferenceSurface M).1 x).2.1) = _
    rw [href]
    apply Prod.ext <;> dsimp [t, sosMixedLiftTranslation] <;> omega
  have key (z : ↥(interfaceGroupAtoms g)) (v : ℤ × ℤ) (d : InterfaceColumnTransitionData) :=
    (interfaceAtomChartSwap_selected_record_iff_of_component (Classical.choice (hf z))
      _ _ x Q hi hi' hFQ hc hcomp v l.2.2 d).trans
      (reanchored_column_record_iff (f z).1 J _ v l.2.2 d)
  ext p
  constructor
  · rintro ⟨z, hz, e, he, v, hv, ha, rfl⟩
    obtain ⟨ha', e', he', hv', hr⟩ := (key ⟨z, hz⟩ v _).mp ⟨ha, e, he, hv, rfl⟩
    refine ⟨(f ⟨z, hz⟩).1, (f ⟨z, hz⟩).2, e', he', v - (J, J), hv', ha', ?_⟩
    exact Prod.ext (hbase v) (by rw [hh] at hr; exact hr.symm)
  · rintro ⟨z, hz, e, he, v', hv, ha, rfl⟩
    obtain ⟨w, hw⟩ := f.surjective ⟨z, hz⟩
    let v := v' + (J, J)
    have hv' : v - (J, J) = v' := add_sub_cancel_right _ _
    have hpair := key w v (interfaceColumnTransitionDataOf
      (fun k => e.configuration (v'.1, v'.2, k)) t.2.2)
    rw [hw, hv', hh] at hpair
    obtain ⟨ha', e', he', hs, hr⟩ := hpair.mpr ⟨ha, e, he, hv, rfl⟩
    refine ⟨w.1, w.2, e', he', v, hs, ha', ?_⟩
    exact Prod.ext (by rw [hbase, hv']) hr.symm

end
end TiltedIsing.Impl.Interface

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceHistoryCopy
public import TiltedIsing.Impl.Interface.InterfacePlanarHistoryReanchor
public import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityAndBound

/-! # Translated charts for planar history lift and copy -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

namespace InterfaceHistoryChart

/-- Translate a chart with its sheet, face-neighbor buffer and transverse
one-square neighborhoods, without changing its quotient lattice. -/
def translate {n a b : ℕ+} (ch : InterfaceHistoryChart n a b) (d : Cube) :
    InterfaceHistoryChart n a b := by
  let W := ch.W.image (· + d)
  let T := (· - d) ⁻¹' ch.T
  let V := fun j => (· - axisPlanePoint j d) ⁻¹' ch.V j
  have proj (j : Fin 3) (x : Cube) :
      axisPlanePoint j (x + d) = axisPlanePoint j x + axisPlanePoint j d :=
    (axisProjection j).map_add x d
  have mem (x : Cube) (hx : x ∈ (W : Set Cube)) : ∃ c ∈ ch.W, c + d = x :=
    Finset.mem_image.mp (show x ∈ ch.W.image (· + d) from hx)
  refine ⟨W, T, V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := mem x hx
    simpa only [T, Set.mem_preimage, add_sub_cancel_right] using ch.sheet_subset hc
  · intro x hx y hy he
    let π := QuotientAddGroup.mk' (physicalLattice n a b)
    change π x = π y at he
    have h : π (x - d) = π (y - d) := by rw [map_sub, map_sub, he]
    exact sub_left_inj.mp (ch.inj hx hy h)
  · intro j x hx
    obtain ⟨c, hc, rfl⟩ := mem x hx
    have hadd : c + d + TiltedIsing.unitVec j - d = c + TiltedIsing.unitVec j := by abel
    have hsub : c + d - TiltedIsing.unitVec j - d = c - TiltedIsing.unitVec j := by abel
    simpa only [T, Set.mem_preimage, hadd, hsub] using ch.neighbors j c hc
  · intro j x hx
    obtain ⟨c, hc, rfl⟩ := mem x hx
    simpa only [V, Set.mem_preimage, proj, add_sub_cancel_right] using ch.squares j hc
  · rintro j _ ⟨x, hx, rfl⟩ y hxy
    obtain ⟨c, hc, rfl⟩ := mem x hx
    let a := axisPlanePoint j c
    let b := axisPlanePoint j d
    rw [proj] at hxy
    change SqStarAdj (a + b) y at hxy
    have h : SqStarAdj a (y - b) := by
      rcases hxy with ⟨hne, hdist⟩
      refine ⟨fun e => hne (eq_sub_iff_add_eq.mp e), ?_⟩
      have h₁ : a.1 - (y - b).1 = (a + b).1 - y.1 := by
        simp only [Prod.fst_sub, Prod.fst_add]
        abel
      have h₂ : a.2 - (y - b).2 = (a + b).2 - y.2 := by
        simp only [Prod.snd_sub, Prod.snd_add]
        abel
      simpa only [h₁, h₂] using hdist
    exact ch.star j _ ⟨c, hc, rfl⟩ _ h
  · intro j x hx y hy he
    let π := QuotientAddGroup.mk' (axisPeriodMap n a b j).range
    change π x = π y at he
    have h : π (x - axisPlanePoint j d) = π (y - axisPlanePoint j d) := by
      rw [map_sub, map_sub, he]
    exact sub_left_inj.mp (ch.transverse_inj j hx hy h)

/-- Membership in the translated sheet is checked at the original cube. -/
theorem mem_translate_sheet_iff {n a b : ℕ+} (ch : InterfaceHistoryChart n a b)
    (d x : Cube) :
    x + d ∈ (ch.translate d).W ↔ x ∈ ch.W := by
  change x + d ∈ ch.W.image (· + d) ↔ _
  constructor
  · rintro h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    exact add_right_cancel he ▸ hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

end InterfaceHistoryChart

/-- A confined history stays confined when the chart and all stages are
translated together. -/
theorem InterfaceFinitePlanarHistory.confinedTo_translate
    {n a b : ℕ+} {φ : PlanarFootprintReference}
    (ch : InterfaceHistoryChart n a b) (H : InterfaceFinitePlanarHistory φ) (d : Cube)
    (hH : H.ConfinedTo ch.W) :
    (H.shift (-d)).ConfinedTo (ch.translate d).W := by
  have mem (x : Cube) : x ∈ (ch.translate d).W ↔ x - d ∈ ch.W := by
    have h := ch.mem_translate_sheet_iff d (x - d)
    rwa [sub_add_cancel] at h
  constructor
  · intro x hx
    apply (mem x).mpr
    apply hH.1
    simp only [SosFinitePlanarHistory.modificationWindow, Finset.mem_union,
      Finset.mem_biUnion] at hx ⊢
    rcases hx with ((hx | hx) | ⟨e, he, hx⟩) | ⟨e, he, hx⟩
    · exact Or.inl (Or.inl (Or.inl (by
        simpa only [SosFinitePlanarHistory.changes, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq, InterfaceFinitePlanarHistory.shift, SosFinitePlanarHistory.shift,
          planarHistory_stateShift, planarHistory_referenceShift, sosLocalitySpinShift,
          sub_eq_add_neg] using hx)))
    · exact Or.inl (Or.inl (Or.inr (by
        simpa only [SosFinitePlanarHistory.changes, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq, InterfaceFinitePlanarHistory.shift, SosFinitePlanarHistory.shift,
          planarHistory_stateShift, planarHistory_referenceShift, sosLocalitySpinShift,
          sub_eq_add_neg] using hx)))
    · let f := planarHistory_defectShift (-d) 0 φ.spin (φ.ends 0)
      change e ∈ H.lower.outerDefects.image f at he
      obtain ⟨e', he', heq⟩ := Finset.mem_image.mp he
      subst e
      exact Or.inl (Or.inr ⟨e', he', by
        simpa only [SosFinitePlanarHistory.changes, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq, f, planarHistory_defectShift, planarHistory_stateShift,
          planarHistory_referenceShift, sosLocalitySpinShift, sub_eq_add_neg] using hx⟩)
    · let f := planarHistory_defectShift (-d) 1 H.lower.intermediate.1
        (planarHistory_state_ends H.lower.intermediate 1 (φ.ends 1))
      change e ∈ H.lower.innerDefects.image f at he
      obtain ⟨e', he', heq⟩ := Finset.mem_image.mp he
      subst e
      exact Or.inr ⟨e', he', by
        change x - d ∈ SosFinitePlanarHistory.changes e'.1
        change x ∈ SosFinitePlanarHistory.changes (f e').1 at hx
        have hne : e'.1.1 (x + -d) ≠ H.lower.intermediate.1 (x + -d) :=
          (Set.Finite.mem_toFinset _).mp hx
        simpa only [SosFinitePlanarHistory.changes, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq, sub_eq_add_neg] using hne⟩
  · intro e he x hx
    change e ∈ H.vertical.image (planarVerticalShift (-d)
      (planarHistory_state_ends H.lower.finalState 2 (φ.ends 2))) at he
    obtain ⟨e', he', heq⟩ := Finset.mem_image.mp he
    subst e
    exact hH.2 e' he' (x - d) (fun h => hx ((mem x).mpr h))

/-- The periodic reference translated by `K` induces precisely the
translated planar reference. -/
theorem planarHistory_reference_diagonal_translate {n a b : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1) (K : ℤ) :
    planarHistory_referenceShift (-sosMixedLiftTranslation K) (planarHistory_reference φ hφ) =
      planarHistory_reference (sosMixedLiftTranslateReference K φ)
        (sosMixedLiftTranslate_monotone K φ hφ) := rfl

/-- Translate a confined planar history and its chart, then copy to the
same torus. The copied interface spins are the original copy translated
by the same diagonal vector. -/
theorem interfaceCopyHistory_interface_diagonal_translate {n a b : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1) (K : ℤ)
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hH : H.ConfinedTo ch.W) :
    let d := sosMixedLiftTranslation K
    let eq := planarHistory_reference_diagonal_translate φ hφ K
    let J := eq ▸ H.shift (-d)
    ∃ hJ : J.ConfinedTo (ch.translate d).W,
      (interfaceCopyHistory (ch.translate d) J hJ.1 hJ.2).interface =
        sosMixedLiftTranslateConfiguration K
          (interfaceCopyHistory ch H hH.1 hH.2).interface := by
  intro d eq J
  have hJ : J.ConfinedTo (ch.translate d).W := H.confinedTo_translate ch d hH
  have hJσ : J.interface.1 = sosLocalitySpinShift (-d) H.interface.1 := rfl
  refine ⟨hJ, ?_⟩
  let q : Cube → Cube ⧸ physicalLattice n a b := QuotientAddGroup.mk
  have qadd (x y : Cube) : q (x + y) = q x + q y :=
    (QuotientAddGroup.mk' (physicalLattice n a b)).map_add x y
  have qsub (x y : Cube) : q (x - y) = q x - q y :=
    (QuotientAddGroup.mk' (physicalLattice n a b)).map_sub x y
  let ch' := ch.translate d
  let σ := interfaceLocalInterface ch H hH.1 hH.2
  let σ' := interfaceLocalInterface ch' J hJ.1 hJ.2
  funext c
  change (LocalCopy.copy q _ (ch'.W : Set Cube) σ').1 (q c) =
    (LocalCopy.copy q _ (ch.W : Set Cube) σ).1 (q (c - d))
  by_cases hh : q (c - d) ∈ q '' (ch.W : Set Cube)
  · obtain ⟨x, hx, he⟩ := hh
    have hx' : x + d ∈ ch'.W := (ch.mem_translate_sheet_iff d x).mpr hx
    have he' : q (x + d) = q c := by rw [qadd, he, ← qadd, sub_add_cancel]
    rw [← he', ← he, LocalCopy.copy_on_patch _ _ _ (ch'.inj.mono ch'.sheet_subset) σ' hx',
      LocalCopy.copy_on_patch _ _ _ (ch.inj.mono ch.sheet_subset) σ hx]
    change J.interface.1 (x + d) = H.interface.1 x
    rw [hJσ]
    change H.interface.1 (x + d + -d) = H.interface.1 x
    rw [add_neg_cancel_right]
  · have hh' : q c ∉ q '' (ch'.W : Set Cube) := by
      rintro ⟨y, hy, he⟩
      have hy' : y - d ∈ ch.W := (ch.mem_translate_sheet_iff d (y - d)).mp (by
        rwa [sub_add_cancel])
      exact hh ⟨y - d, hy', by rw [qsub, he, qsub]⟩
    rw [(LocalCopy.copy q _ (ch'.W : Set Cube) σ').2 _ hh',
      (LocalCopy.copy q _ (ch.W : Set Cube) σ).2 _ hh]
    exact rfl

end
end TiltedIsing.Impl.Interface

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePeriodicReanchorRegrouping
public import TiltedIsing.Impl.Interface.InterfacePlanarWindowReanchorLabels
public import TiltedIsing.Impl.Interface.InterfacePlanarReanchorEquiv
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionKernelNode

/-! # Physical window data in reanchored coordinates -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The physical ball window at the translated reference is the face-orbit
image of the original window. The diagonal triangles are identical. -/
theorem interfacePerturbedWindowFaces_diagonalTranslate
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b) (K : ℤ)
    (T : Finset (QuotientHexVertex (diagonalLattice n a b))) :
    interfacePerturbedWindowFaces (sosMixedLiftTranslateReference K φ) T =
      (interfacePerturbedWindowFaces φ T).map (interfaceDiagonalFaceEquiv n a b K).toEmbedding := by
  let e := interfaceDiagonalFaceEquiv n a b K
  have hr :
      (interfacePositiveBudgetReferencePatch n a b (sosMixedLiftTranslateReference K φ) : Set _) =
        e '' (interfacePositiveBudgetReferencePatch n a b φ : Set _) := by
    simp only [interfacePositiveBudgetReferencePatch_coe, interfaceQuotientFaces]
    change _ '' orientedReferenceFaces (sosMixedLiftTranslateConfiguration K φ.1) = _
    rw [← sosMixedLiftTranslate_orientedReferenceFaces, Set.image_image, Set.image_image]
    apply congrArg (fun f => f '' orientedReferenceFaces φ.1)
    funext q
    exact (interfaceDiagonalFaceEquiv_quotient n a b K q).symm
  ext q
  simp only [interfacePerturbedWindowFaces, Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hq, hT⟩
    obtain ⟨p, hp, rfl⟩ := hr ▸ (show q ∈
      (interfacePositiveBudgetReferencePatch n a b (sosMixedLiftTranslateReference K φ) : Set _) from hq)
    exact ⟨p, ⟨hp, (interfaceDiagonalFaceEquiv_triangles n a b K p) ▸ hT⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hT⟩, rfl⟩
    refine ⟨?_, (interfaceDiagonalFaceEquiv_triangles n a b K p).symm ▸ hT⟩
    change e p ∈ (interfacePositiveBudgetReferencePatch n a b (sosMixedLiftTranslateReference K φ) : Set _)
    rw [hr]
    exact ⟨p, hp, rfl⟩

/-- A diagonal reanchoring of a coordinate box adds the same integer to
each endpoint. -/
theorem interfaceCubeBox_mem_diagonalTranslate (L R : Fin 3 → ℤ) (K : ℤ) (x : Cube) :
    x + sosMixedLiftTranslation K ∈ planarHistory_cubeBox (fun j => L j + K) (fun j => R j + K) ↔
      x ∈ planarHistory_cubeBox L R := by
  rw [planarHistory_mem_cubeBox, planarHistory_mem_cubeBox]
  have hc (j : Fin 3) : cubeCoord (x + sosMixedLiftTranslation K) j = cubeCoord x j + K := by
    fin_cases j <;> rfl
  simp only [hc, add_le_add_iff_right]

/-- A translated box chart and the chart with shifted endpoints have the
same finite sheet. -/
theorem interfaceWindowBoxChart_translate_sheet
    {n a b : ℕ+} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
    (L R : Fin 3 → ℤ) (ω K : ℤ) (hω0 : 0 ≤ ω)
    (hω : ∀ j, R j - L j ≤ ω)
    (hω' : ∀ j, R j + K - (L j + K) ≤ ω)
    (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ)) :
    ((interfaceWindowBoxChart n a b c hc hc1 ha hb L R ω hω0 hω hn).translate
      (sosMixedLiftTranslation K)).W =
    (interfaceWindowBoxChart n a b c hc hc1 ha hb (fun j => L j + K) (fun j => R j + K)
      ω hω0 hω' hn).W := by
  let d := sosMixedLiftTranslation K
  have hL : interfaceBoxLower (fun j => L j + K) ω = fun j => interfaceBoxLower L ω j + K := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · change L 2 + K - ω - 1 = L 2 - ω - 1 + K
      abel
  have hR : interfaceBoxUpper (fun j => R j + K) ω = fun j => interfaceBoxUpper R ω j + K := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · change R 2 + K + ω + 1 = R 2 + ω + 1 + K
      abel
  ext x
  let ch := interfaceWindowBoxChart n a b c hc hc1 ha hb L R ω hω0 hω hn
  have hleft : x ∈ (ch.translate d).W ↔ x - d ∈ ch.W := by
    simpa only [sub_add_cancel] using ch.mem_translate_sheet_iff d (x - d)
  rw [hleft]
  change x - d ∈ planarHistory_boxWindow (interfaceBoxLower L ω) (interfaceBoxUpper R ω) ↔
    x ∈ planarHistory_boxWindow (interfaceBoxLower (fun j => L j + K) ω)
      (interfaceBoxUpper (fun j => R j + K) ω)
  rw [hL, hR]
  unfold planarHistory_boxWindow
  have hl : (fun j => interfaceBoxLower L ω j + K - 1) =
      (fun j => interfaceBoxLower L ω j - 1 + K) := by funext j; abel
  have hu : (fun j => interfaceBoxUpper R ω j + K + 1) =
      (fun j => interfaceBoxUpper R ω j + 1 + K) := by funext j; abel
  rw [hl, hu]
  simpa only [d, sub_add_cancel] using
    (interfaceCubeBox_mem_diagonalTranslate (fun j => interfaceBoxLower L ω j - 1)
      (fun j => interfaceBoxUpper R ω j + 1) K (x - d)).symm

/-- Copying a confined history only depends on the sheet. Each copy agrees
with the planar spin on the sheet and the periodic reference outside it. -/
theorem interfaceCopyHistory_eq_of_sheet_eq
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch ch' : InterfaceHistoryChart n a b) (he : ch.W = ch'.W)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hH : H.ConfinedTo ch.W) (hH' : H.ConfinedTo ch'.W) :
    interfaceCopyHistory ch H hH.1 hH.2 = interfaceCopyHistory ch' H hH'.1 hH'.2 := by
  apply CompleteInterfaceHistory.eq_of_interface
  funext x
  let π : Cube → Cube ⧸ physicalLattice n a b := QuotientAddGroup.mk
  have val (chart : InterfaceHistoryChart n a b) (h : H.ConfinedTo chart.W) (y : Cube) :
      (interfaceCopyHistory chart H h.1 h.2).interface y =
        (LocalCopy.copy _ _ (chart.W : Set Cube) (interfaceLocalInterface chart H h.1 h.2)).1 (π y) := rfl
  by_cases hx : π x ∈ π '' (ch.W : Set Cube)
  · obtain ⟨y, hy, hyx⟩ := hx
    rw [val ch hH, val ch' hH', ← hyx, LocalCopy.copy_on_patch _ _ _ (ch.inj.mono ch.sheet_subset) _ hy,
      LocalCopy.copy_on_patch _ _ _ (ch'.inj.mono ch'.sheet_subset) _ (he ▸ hy)]
    rfl
  · have hx' : π x ∉ π '' (ch'.W : Set Cube) := he ▸ hx
    exact ((interfaceCopyHistory_localized ch H hH.1 hH.2).interface x hx).trans
      ((interfaceCopyHistory_localized ch' H hH'.1 hH'.2).interface x hx').symm

/-- The retained planar class is independent of the chart buffers once
the sheet is fixed. -/
theorem interfacePlanarWindowClass_eq_of_sheet_eq
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch ch' : InterfaceHistoryChart n a b) (he : ch.W = ch'.W)
    (enlarge : Finset (@InterfaceProposedGroupHistory n a b φ hφ) → Finset (InterfaceFaceOf n a b))
    (W : Finset (InterfaceFaceOf n a b)) :
    InterfacePlanarWindowClass ch enlarge W = InterfacePlanarWindowClass ch' enlarge W := by
  ext H
  constructor
  · rintro ⟨h, X, hX⟩
    have h' : H.ConfinedTo ch'.W := he ▸ h
    exact ⟨h', X, hX.trans (interfaceCopyHistory_eq_of_sheet_eq ch ch' he H h h')⟩
  · rintro ⟨h', X, hX⟩
    have h : H.ConfinedTo ch.W := he.symm ▸ h'
    exact ⟨h, X, hX.trans (interfaceCopyHistory_eq_of_sheet_eq ch' ch he.symm H h' h)⟩

/-- The planar lozenge window reanchors by translating its reference
faces, since membership in the projected window is fixed. -/
theorem interfacePlanarWindowFaces_diagonalTranslate
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b) (K : ℤ) (Z : Set HexVertex) :
    {q ∈ orientedReferenceFaces (sosMixedLiftTranslateReference K φ).1 |
      ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z} =
    sosMixedTranslateOrientedFace K '' {q ∈ orientedReferenceFaces φ.1 |
      ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z} := by
  ext q
  constructor
  · rintro ⟨hq, hZ⟩
    have hq' : q ∈ sosMixedTranslateOrientedFace K '' orientedReferenceFaces φ.1 := by
      rw [sosMixedLiftTranslate_orientedReferenceFaces]
      exact hq
    obtain ⟨p, hp, rfl⟩ := hq'
    exact ⟨p, ⟨hp, (projectedPlaquetteTriangles_diagonalTranslate K p.1) ▸ hZ⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hZ⟩, rfl⟩
    refine ⟨?_, (projectedPlaquetteTriangles_diagonalTranslate K p.1).symm ▸ hZ⟩
    change _ ∈ orientedReferenceFaces (sosMixedLiftTranslateConfiguration K φ.1)
    rw [← sosMixedLiftTranslate_orientedReferenceFaces]
    exact ⟨p, hp, rfl⟩

private theorem diagonalTranslatePatternCast_val
    {φ ψ : PlanarFootprintReference} {F G : Set OrientedReferenceFace}
    (hφ : φ = ψ) (hF : F = G) (H : InterfacePlanarPatternHistory φ F) :
    (Equiv.cast (congrArg₂ InterfacePlanarPatternHistory hφ hF) H).1 = hφ ▸ H.1 := by
  subst ψ
  subst G
  rfl

/-- The diagonal translation gives a bijection of literal planar pattern
histories over the two reference lifts. -/
theorem interfacePlanarPatternHistory_diagonalTranslateEquiv
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (K : ℤ) (F G : Set OrientedReferenceFace) (he : sosMixedTranslateOrientedFace K '' F = G) :
    ∃ e : InterfacePlanarPatternHistory (planarHistory_reference φ hφ) F ≃
        InterfacePlanarPatternHistory (planarHistory_reference (sosMixedLiftTranslateReference K φ)
          (sosMixedLiftTranslate_monotone K φ hφ)) G,
      ∀ H, (e H).1 = (planarHistory_reference_diagonal_translate φ hφ K) ▸
        H.1.shift (-sosMixedLiftTranslation K) := by
  let d := sosMixedLiftTranslation K
  have hF : sosLocalityFaceShift (-d) ⁻¹' F = G := by
    rw [← he]
    ext q
    constructor
    · intro h
      exact ⟨sosLocalityFaceShift (-d) q, h, by
        rcases q with ⟨⟨c, i⟩, b⟩
        change ((c + -d + d, i), b) = ((c, i), b)
        rw [neg_add_cancel_right]⟩
    · rintro ⟨p, hp, rfl⟩
      change sosLocalityFaceShift (-d) (sosMixedTranslateOrientedFace K p) ∈ F
      rcases p with ⟨⟨c, i⟩, b⟩
      change ((c + d + -d, i), b) ∈ F
      rwa [add_neg_cancel_right]
  let h := planarHistory_reference_diagonal_translate φ hφ K
  refine ⟨(interfacePlanarPatternHistory_shiftEquiv F (-d)).trans
    (Equiv.cast (congrArg₂ InterfacePlanarPatternHistory h hF)), ?_⟩
  intro H
  change (Equiv.cast (congrArg₂ InterfacePlanarPatternHistory h hF)
    (interfacePlanarPatternHistory_shiftEquiv F (-d) H)).1 = _
  refine (diagonalTranslatePatternCast_val h hF _).trans ?_
  rw [interfacePlanarPatternHistory_shiftEquiv_apply]
  rfl

/-- Confinement of the shifted history on the shifted sheet is equivalent
to confinement in the original coordinates. -/
theorem InterfaceFinitePlanarHistory.confinedTo_translate_iff
    {n a b : ℕ+} {φ : PlanarFootprintReference}
    (ch : InterfaceHistoryChart n a b) (H : InterfaceFinitePlanarHistory φ) (d : Cube) :
    (H.shift (-d)).ConfinedTo (ch.translate d).W ↔ H.ConfinedTo ch.W := by
  refine ⟨fun hs => ⟨?_, ?_⟩, InterfaceFinitePlanarHistory.confinedTo_translate ch H d⟩
  · intro x hx
    apply (ch.mem_translate_sheet_iff d x).mp
    apply hs.1
    simp only [SosFinitePlanarHistory.modificationWindow, Finset.mem_union, Finset.mem_biUnion] at hx ⊢
    rcases hx with ((hx | hx) | ⟨e, he, hx⟩) | ⟨e, he, hx⟩
    · exact Or.inl (Or.inl (Or.inl (by
        simpa only [SosFinitePlanarHistory.changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          InterfaceFinitePlanarHistory.shift, SosFinitePlanarHistory.shift, planarHistory_stateShift,
          planarHistory_referenceShift, sosLocalitySpinShift, add_neg_cancel_right] using hx)))
    · exact Or.inl (Or.inl (Or.inr (by
        simpa only [SosFinitePlanarHistory.changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          InterfaceFinitePlanarHistory.shift, SosFinitePlanarHistory.shift, planarHistory_stateShift,
          planarHistory_referenceShift, sosLocalitySpinShift, add_neg_cancel_right] using hx)))
    · let f := planarHistory_defectShift (-d) 0 φ.spin (φ.ends 0)
      refine Or.inl (Or.inr ⟨f e, Finset.mem_image_of_mem f he, ?_⟩)
      simpa only [SosFinitePlanarHistory.changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, f,
        planarHistory_defectShift, planarHistory_stateShift, planarHistory_referenceShift,
        sosLocalitySpinShift, add_neg_cancel_right] using hx
    · let f := planarHistory_defectShift (-d) 1 H.lower.intermediate.1
        (planarHistory_state_ends H.lower.intermediate 1 (φ.ends 1))
      refine Or.inr ⟨f e, Finset.mem_image_of_mem f he, ?_⟩
      apply (Set.Finite.mem_toFinset _).mpr
      change e.1.1 (x + d + -d) ≠ H.lower.intermediate.1 (x + d + -d)
      rw [add_neg_cancel_right]
      exact (Set.Finite.mem_toFinset _).mp hx
  · intro e he x hx
    let f := planarVerticalShift (-d)
      (planarHistory_state_ends H.lower.finalState 2 (φ.ends 2))
    have he' : f e ∈ (H.shift (-d)).vertical := Finset.mem_image_of_mem f he
    have hv := hs.2 (f e) he' (x + d) (fun h => hx ((ch.mem_translate_sheet_iff d x).mp h))
    change e.1.1 (x + d + -d) = H.lower.finalState.1 (x + d + -d) at hv
    rwa [add_neg_cancel_right] at hv

end
end TiltedIsing.Impl.Interface

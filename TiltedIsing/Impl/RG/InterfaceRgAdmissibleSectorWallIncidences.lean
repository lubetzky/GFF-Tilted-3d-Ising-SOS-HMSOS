-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorOuterRows
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryCompleteIncidences

/-! # Exact contact images of the outer and vertical wall incidences -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- At an occupied third-stage wall slot, the actual incidence has exactly
the contact faces of the full projected straight row (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_verticalWallIncidence_eq_row {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (d : ↥X.history.verticalDefects) (x : Square) (w : Fin 2) :
    let S := U.sectorEquiv s
    let P := auxiliaryPeriodMap S
    let φ := auxiliaryReference S
    let J := verticalWallRow φ x w
    let slice := {q ∈ auxiliaryOldOwnerFaces X (.inr d) |
      cylVerticalFaceIndex q = (QuotientAddGroup.mk x, verticalWallNormal w)}
    let contact := fun q : CylOrientedFace P =>
      (U.auxiliaryPlaquetteEquiv s).symm (auxiliaryBondOrbitEquiv S q.1)
    slice.Nonempty →
      ∃ f : Fin J.length ↪ ↥(interfacePerturbedContactFaces U s φ),
        contact '' slice = Set.range (fun k => (f k).val) ∧
        ∀ k, auxiliaryContactReferenceTile U s (f k) =
          projectPeriodicTile S.n S.Θ₁ S.Θ₂ (J.tile k.val) := by
  intro S P φ J slice contact hne
  obtain ⟨I, _, hrows⟩ := auxiliaryHistory_verticalIncidence_eq_rows X d
  let j := verticalWallNormal w
  obtain ⟨q, hq⟩ := hne
  have hi := ((hrows x j q).mp hq).1
  obtain ⟨f, hf, htile⟩ := auxiliaryHistory_verticalWall_tile_row U s X d x w
  let face (k : ℕ) : OrientedReferenceFace :=
    (((x.1, x.2, TiltedIsing.columnHeight φ x - 1 - (k : ℤ)), j), true)
  have hcontact (k : Fin J.length) : contact (cylOrientedFace P (face k.val)) = (f k).val := by
    apply (U.auxiliaryPlaquetteEquiv s).injective
    rw [hf k]
    exact Equiv.apply_symm_apply _ _
  have hmem (q : CylOrientedFace P) :
      q ∈ slice ↔ ∃ k : Fin J.length, q = cylOrientedFace P (face k.val) := by
    change (_ ∧ _) ↔ _
    rw [hrows, and_iff_right hi]
    constructor
    · rintro (⟨hj, _⟩ | ⟨v, hv, k, hk, rfl⟩)
      · have hn : j ≠ 2 := by fin_cases w <;> decide
        exact (hn hj).elim
      · have he : v = w := by
          fin_cases v <;> fin_cases w <;> simp_all [j, verticalWallNormal]
        subst v
        exact ⟨⟨k, hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact Or.inr ⟨w, rfl, k.val, k.isLt, rfl⟩
  refine ⟨f, ?_, htile⟩
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨k, rfl⟩ := (hmem r).mp hr
    exact ⟨k, (hcontact k).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, (hmem _).mpr ⟨k, rfl⟩, hcontact k⟩

/-- At an occupied outer-stage wall slot, the actual incidence has exactly
the contact faces of the full projected straight row (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_outerWallIncidence_eq_row {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (d : CylHistoryOuterDefect X.history.lower) (x : Square) (w : Fin 2) :
    let S := U.sectorEquiv s
    let P := auxiliaryPeriodMap S
    let rot := cylRotOrbitEquiv P 0
    let φ := auxiliaryReference S
    let slice := {q ∈ rot '' auxiliaryOldOwnerFaces X (.inl (.inl d)) |
      cylVerticalFaceIndex q = (QuotientAddGroup.mk x, verticalWallNormal w)}
    let contact := fun q => (U.auxiliaryPlaquetteEquiv s).symm
      (auxiliaryBondOrbitEquiv S (rot.symm q).1)
    slice.Nonempty →
      ∃ J : StraightRow,
        ∃ f : Fin J.length ↪ ↥(interfacePerturbedContactFaces U s φ),
          contact '' slice = Set.range (fun k => (f k).val) ∧
          ∀ k, auxiliaryContactReferenceTile U s (f k) =
            projectPeriodicTile S.n S.Θ₁ S.Θ₂ (J.tile k.val) := by
  intro S P rot φ slice contact hne
  obtain ⟨I, _, hrows⟩ := auxiliaryHistory_outerIncidence_eq_rows X d
  let σ := axisRotatedConfig 0 φ
  let j := verticalWallNormal w
  let m := (verticalWallRow σ x w).length
  let a := TiltedIsing.columnHeight σ x - (m : ℤ)
  obtain ⟨q, hq⟩ := hne
  have hi := ((hrows x j q).mp hq).1
  obtain ⟨J, hlen, f, hf, htile⟩ := auxiliaryHistory_outerWall_tile_row U s X d x w
  let face (k : ℕ) : OrientedReferenceFace := (((x.1, x.2, a + (k : ℤ)), j), true)
  have hcontact (k : Fin J.length) :
      contact (cylOrientedFace (cylRot 0 P) (face k.val)) = (f k).val := by
    apply (U.auxiliaryPlaquetteEquiv s).injective
    dsimp only [contact]
    rw [← cylRotOrbitEquiv_faceUnrot P (face k.val)]
    change U.auxiliaryPlaquetteEquiv s ((U.auxiliaryPlaquetteEquiv s).symm
      (auxiliaryBondOrbitEquiv S (rot.symm (rot (cylOrientedFace P (faceUnrot 0 (face k.val))))).1))
        = U.auxiliaryPlaquetteEquiv s (f k).val
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, hf k]
    rfl
  have hmem (q : CylOrientedFace (cylRot 0 P)) :
      q ∈ slice ↔ ∃ k : Fin J.length, q = cylOrientedFace (cylRot 0 P) (face k.val) := by
    change (_ ∧ _) ↔ _
    rw [hrows, and_iff_right hi]
    change J.length = m at hlen
    constructor
    · rintro (⟨hj, _⟩ | ⟨v, hv, l, hl, rfl⟩)
      · have hn : j ≠ 2 := by fin_cases w <;> decide
        exact (hn hj).elim
      · have he : v = w := by
          fin_cases v <;> fin_cases w <;> simp_all [j, verticalWallNormal]
        subst v
        change l < m at hl
        let k : Fin J.length := ⟨m - 1 - l, by omega⟩
        have hz : a + (k.val : ℤ) = TiltedIsing.columnHeight σ x - 1 - (l : ℤ) := by
          dsimp only [a, k]
          omega
        refine ⟨k, ?_⟩
        rw [show face k.val = (((x.1, x.2, columnHeight σ x - 1 - (l : ℤ)), j), true) by
          simp only [face, hz]]
    · rintro ⟨k, rfl⟩
      have hk := k.isLt
      let l := m - 1 - k.val
      have hl : l < m := by dsimp only [l]; omega
      have hz : a + (k.val : ℤ) = TiltedIsing.columnHeight σ x - 1 - (l : ℤ) := by
        dsimp only [a, l]
        omega
      exact Or.inr ⟨w, rfl, l, hl, by simp only [face, hz]; rfl⟩
  refine ⟨J, f, ?_, htile⟩
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨k, rfl⟩ := (hmem r).mp hr
    exact ⟨k, (hcontact k).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, (hmem _).mpr ⟨k, rfl⟩, hcontact k⟩

end
end TiltedIsing.Impl.RG

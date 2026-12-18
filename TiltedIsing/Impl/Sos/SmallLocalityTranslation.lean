-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityLiftAlignment
public import TiltedIsing.Impl.Sos.SmallLocalityFrozenEnergy
public import TiltedIsing.Impl.Sos.SmallLocalityCarrier

/-! # Translation of the actual periodic carrier and frozen energy

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Physical lift choices act on actual
spin fields. Energy covariance is proved with the frozen energy, by
reindexing direction-labelled bond orbits.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Pull back a spin configuration by a physical lattice translation. -/
def sosLocalitySpinShift (v : Cube) (σ : Cube → Bool) : Cube → Bool :=
  fun c => σ (c + v)

/-- Translation preserves each of the source's retained coordinate orders. -/
theorem sosLocalitySpinShift_antitone (v : Cube) (i : Fin 3) (σ : Cube → Bool)
    (hσ : AntitoneIn i σ) : AntitoneIn i (sosLocalitySpinShift v σ) := by
  intro c
  have h := hσ (c + v)
  fin_cases i <;> simpa [sosLocalitySpinShift, stepCube, cubeCoord, setCubeCoord,
    Prod.add_def, add_assoc, add_comm, add_left_comm] using h

/-- Translating a periodic field preserves the prescribed sector and merely
changes its finite slab cutoff. The carrier has no chosen cutoff. -/
theorem sosLocalitySpinShift_periodic {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    ∃ M : ℕ, sosLocalitySpinShift v σ.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  obtain ⟨M₀, hp, hb, ht⟩ := σ.2
  let d : ℝ := (v.2.2 : ℝ) +
    (((Θ₁ : ℕ) : ℝ) * (v.1 : ℝ) + ((Θ₂ : ℕ) : ℝ) * (v.2.1 : ℝ)) / (n : ℕ)
  obtain ⟨M, hM⟩ := exists_nat_gt ((M₀ : ℝ) + |d|)
  have hlevel (c : Cube) : sosLocalitySlabLevel n Θ₁ Θ₂ (c + v) =
      sosLocalitySlabLevel n Θ₁ Θ₂ c + d := by
    simp only [sosLocalitySlabLevel, Prod.fst_add, Prod.snd_add, Int.cast_add, d]
    ring
  refine ⟨M, ?_, ?_, ?_⟩
  · intro c
    have h := hp (c + v)
    simpa [sosLocalitySpinShift, Prod.add_def, add_assoc, add_comm, add_left_comm,
      sub_eq_add_neg] using h
  · intro c hc
    apply hb
    have hc' : sosLocalitySlabLevel n Θ₁ Θ₂ c < -(M : ℝ) := by
      change (c.2.2 : ℝ) + 1 / 2 < _ at hc
      dsimp [sosLocalitySlabLevel]
      linarith
    have hs : sosLocalitySlabLevel n Θ₁ Θ₂ (c + v) < -(M₀ : ℝ) := by
      rw [hlevel]
      linarith [le_abs_self d]
    change ((c + v).2.2 : ℝ) + 1 / 2 < _
    dsimp [sosLocalitySlabLevel] at hs
    simp only [Prod.fst_add, Prod.snd_add] at *
    linarith
  · intro c hc
    apply ht
    have hc' : (M : ℝ) < sosLocalitySlabLevel n Θ₁ Θ₂ c := by
      change _ < (c.2.2 : ℝ) + 1 / 2 at hc
      dsimp [sosLocalitySlabLevel]
      linarith
    have hs : (M₀ : ℝ) < sosLocalitySlabLevel n Θ₁ Θ₂ (c + v) := by
      rw [hlevel]
      linarith [neg_le_abs d]
    change _ < ((c + v).2.2 : ℝ) + 1 / 2
    dsimp [sosLocalitySlabLevel] at hs
    simp only [Prod.fst_add, Prod.snd_add] at *
    linarith

/-- The translated actual surface, with the same periods and offsets. -/
def sosLocalitySurfaceShift {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (σ : PeriodicTorusSurface n Θ₁ Θ₂) : PeriodicTorusSurface n Θ₁ Θ₂ :=
  ⟨sosLocalitySpinShift v σ.1, sosLocalitySpinShift_periodic v σ⟩

/-- Actual surface translation is a bijection; it introduces no lift labels. -/
def sosLocalitySurfaceShiftEquiv (n Θ₁ Θ₂ : ℕ+) (v : Cube) :
    PeriodicTorusSurface n Θ₁ Θ₂ ≃ PeriodicTorusSurface n Θ₁ Θ₂ where
  toFun := sosLocalitySurfaceShift v
  invFun := sosLocalitySurfaceShift (-v)
  left_inv σ := by apply Subtype.ext; funext c; simp [sosLocalitySurfaceShift, sosLocalitySpinShift]
  right_inv σ := by apply Subtype.ext; funext c; simp [sosLocalitySurfaceShift, sosLocalitySpinShift]

/-- Frozen per-cell energy is invariant under every physical translation.
The proof keeps all three bond directions, even when quotient vertices coincide. -/
theorem sosLocalitySurfaceShift_isingEnergy {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    TiltedIsing.isingEnergy n (sosLocalitySurfaceShift v σ).1 =
      TiltedIsing.isingEnergy n σ.1 := by
  let L := physicalLattice n Θ₁ Θ₂
  let e : ((Cube ⧸ L) × Fin 3) ≃ ((Cube ⧸ L) × Fin 3) :=
    { toFun := fun b => (b.1 + QuotientAddGroup.mk v, b.2)
      invFun := fun b => (b.1 - QuotientAddGroup.mk v, b.2)
      left_inv := by intro b; simp
      right_inv := by intro b; simp }
  have hspin (q : Cube ⧸ L) :
      sosSmallLocality_surfaceSpin (sosLocalitySurfaceShift v σ) q =
        sosSmallLocality_surfaceSpin σ (q + QuotientAddGroup.mk v) := by
    induction q using Quotient.inductionOn with | _ c => rfl
  have hmem (b : (Cube ⧸ L) × Fin 3) :
      b ∈ sosLocalityOrbitBonds n Θ₁ Θ₂
        (sosSmallLocality_surfaceSpin (sosLocalitySurfaceShift v σ)) ↔
      e b ∈ sosLocalityOrbitBonds n Θ₁ Θ₂ (sosSmallLocality_surfaceSpin σ) := by
    change (sosSmallLocality_surfaceSpin (sosLocalitySurfaceShift v σ) b.1 ≠
      sosSmallLocality_surfaceSpin (sosLocalitySurfaceShift v σ)
        (b.1 + QuotientAddGroup.mk (TiltedIsing.unitVec b.2))) ↔
      (sosSmallLocality_surfaceSpin σ (b.1 + QuotientAddGroup.mk v) ≠
        sosSmallLocality_surfaceSpin σ
          (b.1 + QuotientAddGroup.mk v + QuotientAddGroup.mk (TiltedIsing.unitVec b.2)))
    rw [hspin, hspin, add_right_comm b.1]
  have hsum := e.tsum_eq (fun b =>
    if b ∈ sosLocalityOrbitBonds n Θ₁ Θ₂ (sosSmallLocality_surfaceSpin σ)
      then (1 : ℤ) else 0)
  have he : (TiltedIsing.isingEnergy n (sosLocalitySurfaceShift v σ).1 : ℤ) =
      TiltedIsing.isingEnergy n σ.1 := by
    rw [← sosSmallLocality_orbitBondIndicator_tsum n Θ₁ Θ₂ (sosLocalitySurfaceShift v σ),
      ← sosSmallLocality_orbitBondIndicator_tsum n Θ₁ Θ₂ σ]
    simpa only [hmem] using hsum
  exact_mod_cast he

/-- Sorting and the actual sector translation commute on the whole carrier. -/
theorem sosLocalitySurfaceShift_tetris {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (σ : PeriodicTorusSurface n Θ₁ Θ₂) (i : Fin 3) :
    tetris i (sosLocalitySurfaceShift v σ).1 = sosLocalitySpinShift v (tetris i σ.1) := by
  funext c
  exact tetris_translate i σ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ σ.1 (Classical.choose_spec σ.2) i) v c

/-- Translation preserves all three monotone-reference conditions. -/
theorem sosLocalitySurfaceShift_monotone {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :
    IsMonotoneSurface (sosLocalitySurfaceShift v φ).1 :=
  ⟨sosLocalitySpinShift_antitone v 0 φ.1 hφ.1,
    sosLocalitySpinShift_antitone v 1 φ.1 hφ.2.1,
    sosLocalitySpinShift_antitone v 2 φ.1 hφ.2.2⟩

/-- A translated surface contains precisely the inverse-translated oriented
faces. This identity retains the occupied-side label on the whole carrier. -/
theorem sosLocalitySurfaceShift_face_iff {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (q : OrientedReferenceFace) :
    q ∈ orientedReferenceFaces (sosLocalitySurfaceShift v φ).1 ↔
      sosLocalityFaceShift v q ∈ orientedReferenceFaces φ.1 := by
  change (_ ≠ _ ∧ _ = _) ↔ (_ ≠ _ ∧ _ = _)
  simp only [sosLocalitySurfaceShift, sosLocalitySpinShift, sosLocalityFaceShift,
    Equiv.coe_fn_mk, add_right_comm]

/-- A diagonal shift pulls back the full periodic face window without
changing its quotient pattern. -/
theorem sosLocalitySurfaceShift_faceWindow {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosSmallLocality_faceWindow (sosLocalitySurfaceShift (K,K,K) φ) P =
      sosLocalityFaceShift (K,K,K) ⁻¹' sosSmallLocality_faceWindow φ P := by
  ext q
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [sosLocalitySurfaceShift_face_iff, sosLocalityFacePeriodicTile_diagonalShift]

/-- Independently chosen containing references can be aligned before
coefficient transport, with the same shift for every summand. No
common-lift premise and no smallness assumption is added. -/
theorem sosSmallLocality_enlargedParts_eq_alignedReference
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    ∃ K : ℤ,
      let ρ := sosLocalitySurfaceShift (K,K,K) ψ
      let hρ := sosLocalitySurfaceShift_monotone (K,K,K) ψ hψ
      sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
        sosEnlargedCoefficients (φ := ρ) (hφ := hρ) S P ∧
      sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P =
        sosEnlargedThinCoefficient (φ := ρ) (hφ := hρ) S P ∧
      sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P =
        sosEnlargedFatCoefficient (φ := ρ) (hφ := hρ) S P := by
  obtain ⟨K,hK⟩ := sosSmallLocality_faceWindow_intrinsicTranslation
    (hφ := hφ) (hψ := hψ) P hPφ hPψ hconn
  let ρ := sosLocalitySurfaceShift (K,K,K) ψ
  let hρ := sosLocalitySurfaceShift_monotone (K,K,K) ψ hψ
  have hwin : sosSmallLocality_faceWindow φ P = sosSmallLocality_faceWindow ρ P := by
    rw [sosLocalitySurfaceShift_faceWindow, ← hK]
    exact (Set.preimage_image_eq _ (sosLocalityFaceShift (K,K,K)).injective).symm
  have hPρ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ρ.1 := by
    intro t ht
    obtain ⟨_, ⟨q,rfl⟩, hq⟩ := hPφ ht
    let f : OrientedReferenceFace := (q.1,true)
    have hf : f ∈ sosSmallLocality_faceWindow φ P := by
      refine ⟨⟨?_, q.2.1⟩, ?_⟩
      · change φ.1 q.1.1 ≠ φ.1 (q.1.1 + TiltedIsing.unitVec q.1.2)
        rw [q.2.1,q.2.2]
        decide
      · change projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 q) ∈ P
        rw [hq]
        exact ht
    rw [hwin] at hf
    have hp := orientedReferenceFace_positive_of_monotone ρ.1 hρ f hf.1
    refine ⟨plaquetteEdge q.1.1 q.1.2, ⟨⟨q.1,hp.2⟩,rfl⟩, hq⟩
  exact ⟨K, sosSmallLocality_enlargedParts_eq_of_faceWindow_eq S P hPφ hPρ hwin⟩

end
end TiltedIsing.Impl.Sos
end

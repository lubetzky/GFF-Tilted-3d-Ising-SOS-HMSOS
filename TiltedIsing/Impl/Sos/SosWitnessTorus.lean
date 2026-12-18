-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosWitnessEnergy
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicProposition

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris

noncomputable section

local instance sosWitnessTorusTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Apply the periodic stack-witness cover theorem to the canonical history cover. The periodic
enumeration clause is kept in the global theorem below, and this helper packages the geometric
application (Proposition 3.21 [`prop:sos-witness`]). -/
theorem sosWitness_torus_apply_of_periodicCover
    {Cw cw : ℝ} {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (hcover : PeriodicWitnessCover Cw cw 75)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (R L B : ℝ) (hR : 2 ≤ R) (hL : Cw * R ^ 2 ≤ L) (hB : Cw * L ≤ B)
    (hSys : R ≤ cw * flatTorusSystole n Θ₁ Θ₂)
    (hMass : B * sosComponentTotalExcess h C ≤
      (sosStackCoverComponentPeriodicTiles h C).card) :
    ∃ W : Finset (PeriodicTile n Θ₁ Θ₂),
      PeriodicStackWitnessConclusion n Θ₁ Θ₂ Cw cw R L B
        (surfacePlaquetteImage φ.1)
        (sosStackCoverComponentPeriodicTiles h C) W
        (sosStackCoverComponentPeriodicPieces h C) := by
  classical
  let T := sosStackCoverComponentPeriodicTiles h C
  let pieces := sosStackCoverComponentPeriodicPieces h C
  have hTsubset : (T : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    have hs' : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s ∈
        Set.range (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) :=
      ⟨s, rfl⟩
    rw [sosStackCoverTileToPeriodicTile_range] at hs'
    exact hs'
  have hTconnected := sosStackCoverComponent_honeycombConnected h C
  have hcoverData := sosStackCover h C
  have hmult : ∀ q ∈ T,
      ((Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
        q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ 75 := by
    intro q hq
    have hm := hcoverData.multiplicity q hq
    have hm' : ((Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
        q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ 50 := by
      exact_mod_cast hm
    linarith
  have hmatch := monotoneSurface_isPerfectMatching
    (physicalFootprintReference φ hφ).spin
    (physicalFootprintReference φ hφ).monotone
    (physicalFootprintReference φ hφ).ends
  let F := physicalFootprintReference φ hφ
  let M := F.matching
  have hM : ∀ e ∈ surfacePlaquetteImage φ.1,
      M.val e.1 = edgeOrientation e.1 e.2 := by
    simpa [M, F, physicalFootprintReference] using F.matching_agreement
  have hE : 1 ≤ sosComponentTotalExcess h C := by
    have hh := sosComponentTotalExcess_ge_two h C
    linarith
  obtain ⟨W, hW⟩ := hcover n Θ₁ Θ₂ R L B
    (sosComponentTotalExcess h C) hR hL hB hE hSys
    (SosStackCoverActualPieceIndex h C)
    (surfacePlaquetteImage φ.1) hmatch.2 M hM T pieces hTsubset
    hTconnected hcoverData.covers hcoverData.count hmult
    hcoverData.rowsInReference
    (fun i hi J hrow => hcoverData.rowsProjectInjectively i J hrow)
    hMass
  exact ⟨W, by simpa [T, pieces] using hW⟩

/-- Uniform periodic witness constants and the stack-cover theorem used to prove the torus
branch (Proposition 3.21 [`prop:sos-witness`]). This is a proof helper; the cover predicate is
not included as an extra conclusion of `sosWitness_torus`. -/
theorem sosWitnessTorusGlobalCoverData :
    ∃ Cw cw : ℝ, 0 < Cw ∧ 0 < cw ∧ PeriodicWitnessEnumeration ∧
      PeriodicWitnessCover Cw cw 75 := by
  obtain ⟨Cw, cw, hCw, hcw, hEnum, hcover, _, _⟩ :=
    periodicWitness 75 (by norm_num : (1 : ℝ) ≤ 75)
  exact ⟨Cw, cw, hCw, hcw, hEnum, hcover⟩

/-- Torus branch of `prop:sos-witness`: a universal pair of geometric constants gives the
deterministic periodic enlargement and all periodic conclusions, including the actual rooted
periodic-union entropy count (Proposition 3.21 [`prop:sos-witness`]). The planar branch is not
part of this torus declaration. -/
theorem sosWitness_torus :
    ∃ Cw cw : ℝ, 0 < Cw ∧ 0 < cw ∧ PeriodicWitnessEnumeration ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1) (R L B : ℝ),
        2 ≤ R → Cw * R ^ 2 ≤ L → Cw * L ≤ B →
        ∀ (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
          (C : (Interface.historyOverlapGraph h).ConnectedComponent),
          B * sosComponentTotalExcess h C ≤
            (sosStackCoverComponentPeriodicTiles h C).card →
          R ≤ cw * flatTorusSystole n Θ₁ Θ₂ →
          ∃ W : Finset (PeriodicTile n Θ₁ Θ₂),
            PeriodicStackWitnessConclusion n Θ₁ Θ₂ Cw cw R L B
              (surfacePlaquetteImage φ.1)
              (sosStackCoverComponentPeriodicTiles h C) W
              (sosStackCoverComponentPeriodicPieces h C) := by
  obtain ⟨Cw, cw, hCw, hcw, hEnum, hcover⟩ := sosWitnessTorusGlobalCoverData
  refine ⟨Cw, cw, hCw, hcw, hEnum, ?_⟩
  intro n Θ₁ Θ₂ φ hφ R L B hR hL hB h C hMass hSys
  exact sosWitness_torus_apply_of_periodicCover hcover h C R L B hR hL hB hSys hMass

/-!
## `sosWitness_torus` (`prop:sos-witness`, torus branch)

Lean statement, verbatim:

```lean
theorem sosWitness_torus :
    ∃ Cw cw : ℝ, 0 < Cw ∧ 0 < cw ∧ PeriodicWitnessEnumeration ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1) (R L B : ℝ),
        2 ≤ R → Cw * R ^ 2 ≤ L → Cw * L ≤ B →
        ∀ (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
          (C : (Interface.historyOverlapGraph h).ConnectedComponent),
          B * sosComponentTotalExcess h C ≤
            (sosStackCoverComponentPeriodicTiles h C).card →
          R ≤ cw * flatTorusSystole n Θ₁ Θ₂ →
          ∃ W : Finset (PeriodicTile n Θ₁ Θ₂),
            PeriodicStackWitnessConclusion n Θ₁ Θ₂ Cw cw R L B
              (surfacePlaquetteImage φ.1)
              (sosStackCoverComponentPeriodicTiles h C) W
              (sosStackCoverComponentPeriodicPieces h C)
```

* `R`, `L`, and `B` are quantified in the source order and `2 ≤ R` is the first scale hypothesis
  at Proposition 3.21 [`prop:sos-witness`].
* `Cw * R² ≤ L` and `Cw * L ≤ B` are the remaining two scale hypotheses at Proposition 3.21 [`prop:sos-witness`].
* `h` and `C` identify a two-step history and one of its carried base components (Proposition 3.21 [`prop:sos-witness`]).
* `B * E(C) ≤ |P_C|` is the low-excess size hypothesis, with `P_C` represented by
  `sosStackCoverComponentPeriodicTiles h C` (Proposition 3.21 [`prop:sos-witness`]).
* `R ≤ cw * flatTorusSystole` is the torus condition `R ≤ c λ` (Proposition 3.21 [`prop:sos-witness`]).
* `W` is fixed by `PeriodicStackWitnessConclusion.construction`, which identifies it with the
  canonical `periodicStackEnlargement`, and `.contains` gives `P_C ⊆ W_C` (Proposition 3.21 [`prop:sos-witness`]).
* `.connected`, `.size`, and `.diameter` give connectedness, `|W_C| ≤ CR|P_C|`, and the torus
  diameter bound (Proposition 3.21 [`prop:sos-witness`]).
* `.classes`, `.remainder_size`, and `.exceptional_counts` give the six radius-R class unions,
  the `CL|P_C|/B` remainder, and the `CR²|P_C|/L` exceptional-orientation count (Proposition 3.21 [`prop:sos-witness`]).
* `.fatness` is the `(C/R+CL/B,R/2)` fatness conclusion (Proposition 3.21 [`prop:sos-witness`]).
* `PeriodicWitnessEnumeration` is the `eq:periodic-union-count` entropy bound under its
  `R ≤ c λ` condition (Proposition 3.21 [`prop:sos-witness`]).
* `.area_diameter` gives `|W_C| ≥ cR diam(P_C)` under `CL/B ≤ c/R²` (Proposition 3.21 [`prop:sos-witness`]).
* The constants are fixed before `n`, the reference, history, component, and scales. The cover
  multiplicity supplied internally to the periodic stack-witness theorem is the source bound 75
  from `lem:sos-stack-cover`; its cover predicate is not added to this node's conclusion.

-/

end

end TiltedIsing.Impl.Sos

end

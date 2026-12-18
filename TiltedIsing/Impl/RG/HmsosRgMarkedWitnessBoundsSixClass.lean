-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBounds
public import TiltedIsing.Impl.Sos.SosMarkedInputFamilyProperties
public import TiltedIsing.Impl.RG.HmsosRgPatternBridge
public import TiltedIsing.Impl.RG.HmsosRgQuotientGeometry
public import TiltedIsing.Impl.RG.MarkedWitnessEntropy
public import TiltedIsing.Impl.RG.HmsosRgInputCheckMarked

import Mathlib.Tactic

/-!
# The six-class marked family on the generic RG torus carrier

§4.1.3 [`sec:hmsos-rg-verification`] defines the marked family as actual connected patterns of at
least `Bβ` tiles with an existential six-class presentation; presentations
are not counted as additional patterns.  This module transports that exact
family to `RGTorusPattern` using the black-anchored tile code.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open Filter Topology
noncomputable section
open scoped Classical

local instance instDecidableEqSixClassPattern (T : RGTorusShape) :
    DecidableEq (RGTorusPattern T) := Classical.decEq _
local instance instDecidableEqSixClassVertex {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- The quotient vertex map induced by a plane translation is the addition action on `QuotientHexVertex`. -/
theorem hmsosRgSixClass_quotientHex_translate
    {L : AddSubgroup HexCoord} (t : HexCoord) (v : HexVertex) :
    quotientHex L (translateHex t v) =
      rgTranslateTorusVertex L (QuotientAddGroup.mk t) (quotientHex L v) := by
  rcases v with ⟨p, b⟩
  simp [quotientHex, translateHex, rgTranslateTorusVertex,
    ← QuotientAddGroup.mk_add]

/-- Translate a periodic plane matching by pulling its orientation back along
the inverse lattice translation. The torus period condition and the local
mate condition are preserved. -/
def hmsosRgSixClassTranslateMatching {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (t : HexCoord) : PeriodicHoneycombMatching L := by
  refine ⟨fun v => M.val (translateHex (-t) v), ?_⟩
  constructor
  · intro v w h
    apply M.property.1
    apply (quotientHex_eq_iff L _ _).mpr
    have h' := (quotientHex_eq_iff L _ _).mp h
    exact ⟨by simpa [translateHex] using h'.1,
      by simpa [translateHex] using h'.2⟩
  · intro v
    let v' := translateHex (-t) v
    have hv : v = translateHex t v' := by
      simp [v', translateHex]
    rw [hv, lozengeNeighbor_translate]
    have hback (w : HexVertex) : translateHex (-t) (translateHex t w) = w := by
      ext <;> simp [translateHex] <;> abel
    simp only [hback]
    exact M.property.2 v'

/-- A periodic matching agrees with its plane edge set after simultaneous
translation of the tiling, preserving the canonical orientation labels. -/
theorem hmsosRgSixClassTranslateMatching_agreement
    {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (t : HexCoord) (e : HexVertex × HexVertex) :
    (hmsosRgSixClassTranslateMatching M t).val e.1 =
      edgeOrientation e.1 e.2 ↔
      M.val (translateHex (-t) e.1) =
        edgeOrientation (translateHex (-t) e.1) (translateHex (-t) e.2) := by
  have hEdge := edgeOrientation_gridTriangleTranslate 1 (-t) e.1 e.2
  have htrans : gridTriangleTranslate 1 (-t) = translateHex (-t) := by
    funext v
    rcases v with ⟨p, b⟩
    change ((p.1 + (1 : ℤ) * (-t).1, p.2 + (1 : ℤ) * (-t).2), b) =
      (p + (-t), b)
    apply congrArg (fun q : HexCoord => (q, b))
    apply Prod.ext
    · simp only [Prod.fst_add]
      ring
    · simp only [Prod.snd_add]
      ring
  have hOri : edgeOrientation e.1 e.2 =
      edgeOrientation (translateHex (-t) e.1) (translateHex (-t) e.2) := by
    rw [htrans] at hEdge
    exact hEdge.symm
  rw [hOri]
  rfl

/-- The fixed enlarged constant selected jointly for the coefficient and
reconstruction containments of the source witness family. -/
noncomputable def hmsosRgSixClassConstant : ℝ :=
  Classical.choose hmsosRgInput_checkMarked

theorem hmsosRgSixClassConstant_ge_one : 1 ≤ hmsosRgSixClassConstant := by
  obtain ⟨cW, hKmark, _, _⟩ := Classical.choose_spec hmsosRgInput_checkMarked
  exact hKmark

private theorem hmsosRgSixClass_pattern_transport
    {T Tc : RGTorusShape} (hshape : T = Tc)
    (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (hLc : rgPeriodLattice Tc.basis = diagonalLattice n Θ₁ Θ₂)
    (P : RGTorusPattern T) :
    hmsosRgPattern T n Θ₁ Θ₂ hL P.1 =
      hmsosRgPattern Tc n Θ₁ Θ₂ hLc
        (Eq.mp (congrArg RGTorusPattern hshape) P).1 := by
  cases hshape
  have hp : hL = hLc := Subsingleton.elim _ _
  cases hp
  rfl

private theorem hmsosRgSixClass_fat_transport
    {T Tc : RGTorusShape} (hshape : T = Tc)
    (P : RGTorusPattern T) (ε r : {x : ℝ // 0 < x}) :
    rgIsFatTorusPattern T P ε r ↔
      rgIsFatTorusPattern Tc (Eq.mp (congrArg RGTorusPattern hshape) P) ε r := by
  cases hshape
  rfl

private theorem hmsosRgSixClass_betaThreshold
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange) :
    (hmsosRgVerifiedCore K hK).betaThreshold ≤ β := by
  simpa [hmsosRgAdmissible, hmsosRgAssemble,
    HmsosRgAssemblyData.betaRange] using hβ

/-- The source six-class witness family on `RGTorusPattern`, decoded to
the physical diagonal lozenge carrier.  Its fixed enlargement is
the constant selected jointly for coefficient and reconstruction
containment by `hmsosRgInput_checkMarked` (§4.1.3 [`sec:hmsos-rg-verification`]). -/
@[expose] def hmsosRgSixClassWitnessFamily
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori) :
    Finset (RGTorusPattern T) :=
  let p := hmsosRgShapePeriods T hT
  let hL := hmsosRgShapePeriods_lattice T hT
  Finset.univ.filter fun P =>
    periodicTilePattern p.1 p.2.1 p.2.2 (hmsosRgPattern T p.1 p.2.1 p.2.2 hL P.1) ∈
      markedWitnessFamily hmsosRgSixClassConstant β p.1 p.2.1 p.2.2

/-- Membership in the transported carrier is exactly membership of its
physical pattern in the duplicate-free six-class family. -/
theorem mem_hmsosRgSixClassWitnessFamily
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (P : RGTorusPattern T) :
    P ∈ hmsosRgSixClassWitnessFamily K hK β T hT ↔
      periodicTilePattern (hmsosRgShapePeriods T hT).1
        (hmsosRgShapePeriods T hT).2.1 (hmsosRgShapePeriods T hT).2.2
        (hmsosRgPattern T (hmsosRgShapePeriods T hT).1
          (hmsosRgShapePeriods T hT).2.1 (hmsosRgShapePeriods T hT).2.2
          (hmsosRgShapePeriods_lattice T hT) P.1) ∈
        markedWitnessFamily hmsosRgSixClassConstant β (hmsosRgShapePeriods T hT).1
          (hmsosRgShapePeriods T hT).2.1 (hmsosRgShapePeriods T hT).2.2 := by
  simp [hmsosRgSixClassWitnessFamily]

/-- Members of the six-class family have the prescribed source minimum
size `Bβ` (§4.1.3 [`sec:hmsos-rg-verification`]). -/
theorem hmsosRgSixClassWitnessFamily_size
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (P : RGTorusPattern T)
    (hP : P ∈ hmsosRgSixClassWitnessFamily K hK β T hT) :
    historyBudget β ≤ (rgTorusPatternSize P : ℝ) := by
  let p := hmsosRgShapePeriods T hT
  let hL := hmsosRgShapePeriods_lattice T hT
  have hmem : periodicTilePattern p.1 p.2.1 p.2.2
      (hmsosRgPattern T p.1 p.2.1 p.2.2 hL P.1) ∈
        markedWitnessFamily hmsosRgSixClassConstant β p.1 p.2.1 p.2.2 := by
    exact (mem_hmsosRgSixClassWitnessFamily K hK β T hT P).mp hP
  have hsize := (markedWitnessFamily_properties hmem).1
  have hblack := hmsosRgPattern_black T p.1 p.2.1 p.2.2 hL P.1
  change historyBudget β ≤
    ((periodicTilePattern p.1 p.2.1 p.2.2
      (hmsosRgPattern T p.1 p.2.1 p.2.2 hL P.1)).card : ℝ) at hsize
  calc
    historyBudget β ≤ ((periodicTilePattern p.1 p.2.1 p.2.2
        (hmsosRgPattern T p.1 p.2.1 p.2.2 hL P.1)).card : ℝ) := hsize
    _ = (rgTorusPatternSize P : ℝ) := by
      have hcard : (periodicTilePattern p.1 p.2.1 p.2.2
          (hmsosRgPattern T p.1 p.2.1 p.2.2 hL P.1)).card =
          rgTorusPatternSize P := by
        rw [periodicTilePattern_card_black hblack,
          hmsosRgPattern_card T p.1 p.2.1 p.2.2 hL]
        rfl
      exact_mod_cast hcard

/-- Every transported six-class pattern is fat at the source scale
`Rβ/2`; the generic quotient fatness is the same geometry under the
plane equivalence (§4.1.3 [`sec:hmsos-rg-verification`]). -/
theorem hmsosRgSixClassWitnessFamily_fat
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (P : RGTorusPattern T) (hP : P ∈ hmsosRgSixClassWitnessFamily K hK β T hT)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ hR : 0 < historyRadius β / 2,
      rgIsFatTorusPattern T P ⟨ε, hε⟩ ⟨historyRadius β / 2, hR⟩ := by
  let p := hmsosRgShapePeriods T hT
  let hL := hmsosRgShapePeriods_lattice T hT
  have hR : 2 ≤ historyRadius β := by
    have hβ' := hmsosRgSixClass_betaThreshold K hK β hβ
    exact (hmsosRgVerifiedCore K hK).radiusTwo β hβ'
  have hβ0 : 0 ≤ β := (hmsosRgAdmissible K hK).beta_positive β hβ |>.le
  have hmem : periodicTilePattern p.1 p.2.1 p.2.2
      (hmsosRgPattern T p.1 p.2.1 p.2.2 hL P.1) ∈
        markedWitnessFamily hmsosRgSixClassConstant β p.1 p.2.1 p.2.2 := by
    exact (mem_hmsosRgSixClassWitnessFamily K hK β T hT P).mp hP
  obtain ⟨_, root, pres, hp⟩ := hmem
  have hdelta : 0 ≤ hmsosRgSixClassConstant *
      (historyThinThreshold β + historyLength β / historyBudget β) := by
    apply mul_nonneg (le_trans (by norm_num) hmsosRgSixClassConstant_ge_one)
    apply add_nonneg
    · exact Real.rpow_nonneg hβ0 _
    · unfold historyLength historyBudget
      positivity
  have hfat := pres.isFatTorus hR hdelta
  have hshape := (hmsosRgShapePeriods_spec T hT).2
  let ε := 70 / historyRadius β + 32 * (hmsosRgSixClassConstant *
    (historyThinThreshold β + historyLength β / historyBudget β))
  have hε : 0 < ε := by
    dsimp [ε]
    have hRpos : 0 < historyRadius β := by linarith
    have hfirst : 0 < 70 / historyRadius β := by positivity
    have hsecond : 0 ≤ 32 * (hmsosRgSixClassConstant *
        (historyThinThreshold β + historyLength β / historyBudget β)) := by
      positivity
    linarith
  have hRpos : 0 < historyRadius β / 2 := by linarith
  have hphys : IsFatTorusPattern p.1 p.2.1 p.2.2
      (periodicTilePattern p.1 p.2.1 p.2.2
        (hmsosRgPattern T p.1 p.2.1 p.2.2 hL P.1) : Set _)
      ⟨ε, hε⟩ ⟨historyRadius β / 2, hRpos⟩ := by
    simpa [ε, hp] using hfat
  let Pc : RGTorusPattern (hmsosRgTorusShape p.1 p.2.1 p.2.2) :=
    Eq.mp (congrArg RGTorusPattern hshape) P
  have hpattern := hmsosRgSixClass_pattern_transport hshape p.1 p.2.1 p.2.2
    hL (hmsosRgPeriodBasis_lattice p.1 p.2.1 p.2.2) P
  rw [hpattern] at hphys
  have hphys' : IsFatTorusPattern p.1 p.2.1 p.2.2
      (periodicTilePattern p.1 p.2.1 p.2.2
        (hmsosRgPattern (hmsosRgTorusShape p.1 p.2.1 p.2.2)
          p.1 p.2.1 p.2.2 (hmsosRgPeriodBasis_lattice p.1 p.2.1 p.2.2) Pc.1) : Set _)
      ⟨ε, hε⟩ ⟨historyRadius β / 2, hRpos⟩ := by
    exact hphys
  have hfat' := (hmsosRgPlaneEquiv_fatPattern p.1 p.2.1 p.2.2 Pc
    ⟨ε,hε⟩ ⟨historyRadius β / 2,hRpos⟩).2 hphys'
  exact ⟨ε, hε, hRpos, (hmsosRgSixClass_fat_transport hshape P
    ⟨ε,hε⟩ ⟨historyRadius β / 2,hRpos⟩).2 hfat'⟩

/-- Uniform explicit fatness error for the whole source six-class family.
This is the actual constant supplied by the six-class remainder estimate,
so it can be used as the `epsilonMarked` of the record. -/
theorem hmsosRgSixClassWitnessFamily_fat_explicit
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (P : RGTorusPattern T) (hP : P ∈ hmsosRgSixClassWitnessFamily K hK β T hT)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange) :
    rgIsFatTorusPattern T P
      ⟨70 / historyRadius β + 32 * (hmsosRgSixClassConstant *
        (historyThinThreshold β + historyLength β / historyBudget β)), by
          have hβ' := hmsosRgSixClass_betaThreshold K hK β hβ
          have hR : 2 ≤ historyRadius β :=
            (hmsosRgVerifiedCore K hK).radiusTwo β hβ'
          have hβ0 : 0 ≤ β := (hmsosRgAdmissible K hK).beta_positive β hβ |>.le
          have hdelta : 0 ≤ hmsosRgSixClassConstant *
              (historyThinThreshold β + historyLength β / historyBudget β) := by
            apply mul_nonneg (le_trans (by norm_num) hmsosRgSixClassConstant_ge_one)
            apply add_nonneg
            · exact Real.rpow_nonneg hβ0 _
            · unfold historyLength historyBudget
              positivity
          have hRpos : 0 < historyRadius β := by linarith
          have hfirst : 0 < 70 / historyRadius β := by positivity
          have hsecond : 0 ≤ 32 * (hmsosRgSixClassConstant *
              (historyThinThreshold β + historyLength β / historyBudget β)) := by positivity
          linarith⟩
      ⟨historyRadius β / 2, by
        have hR : 2 ≤ historyRadius β := by
          have hβ' := hmsosRgSixClass_betaThreshold K hK β hβ
          exact (hmsosRgVerifiedCore K hK).radiusTwo β hβ'
        linarith⟩ := by
  let p := hmsosRgShapePeriods T hT
  let hL := hmsosRgShapePeriods_lattice T hT
  have hR : 2 ≤ historyRadius β := by
    have hβ' := hmsosRgSixClass_betaThreshold K hK β hβ
    exact (hmsosRgVerifiedCore K hK).radiusTwo β hβ'
  have hβ0 : 0 ≤ β := (hmsosRgAdmissible K hK).beta_positive β hβ |>.le
  have hmem : periodicTilePattern p.1 p.2.1 p.2.2
      (hmsosRgPattern T p.1 p.2.1 p.2.2 hL P.1) ∈
        markedWitnessFamily hmsosRgSixClassConstant β p.1 p.2.1 p.2.2 := by
    exact (mem_hmsosRgSixClassWitnessFamily K hK β T hT P).mp hP
  obtain ⟨_, root, pres, hp⟩ := hmem
  have hdelta : 0 ≤ hmsosRgSixClassConstant *
      (historyThinThreshold β + historyLength β / historyBudget β) := by
    apply mul_nonneg (le_trans (by norm_num) hmsosRgSixClassConstant_ge_one)
    apply add_nonneg
    · exact Real.rpow_nonneg hβ0 _
    · unfold historyLength historyBudget
      positivity
  have hfat := pres.isFatTorus hR hdelta
  have hphys : IsFatTorusPattern p.1 p.2.1 p.2.2
      (periodicTilePattern p.1 p.2.1 p.2.2
        (hmsosRgPattern T p.1 p.2.1 p.2.2 hL P.1) : Set _)
      ⟨70 / historyRadius β + 32 * (hmsosRgSixClassConstant *
        (historyThinThreshold β + historyLength β / historyBudget β)), by positivity⟩
      ⟨historyRadius β / 2, by linarith⟩ := by
    simpa [hp] using hfat
  have hshape := (hmsosRgShapePeriods_spec T hT).2
  let Pc : RGTorusPattern (hmsosRgTorusShape p.1 p.2.1 p.2.2) :=
    Eq.mp (congrArg RGTorusPattern hshape) P
  have hpattern := hmsosRgSixClass_pattern_transport hshape p.1 p.2.1 p.2.2
    hL (hmsosRgPeriodBasis_lattice p.1 p.2.1 p.2.2) P
  rw [hpattern] at hphys
  have hphys' : IsFatTorusPattern p.1 p.2.1 p.2.2
      (periodicTilePattern p.1 p.2.1 p.2.2
        (hmsosRgPattern (hmsosRgTorusShape p.1 p.2.1 p.2.2)
          p.1 p.2.1 p.2.2 (hmsosRgPeriodBasis_lattice p.1 p.2.1 p.2.2) Pc.1) : Set _)
      ⟨70 / historyRadius β + 32 * (hmsosRgSixClassConstant *
        (historyThinThreshold β + historyLength β / historyBudget β)), by positivity⟩
      ⟨historyRadius β / 2, by linarith⟩ := by
    exact hphys
  have hfat' := (hmsosRgPlaneEquiv_fatPattern p.1 p.2.1 p.2.2 Pc
    ⟨70 / historyRadius β + 32 * (hmsosRgSixClassConstant *
      (historyThinThreshold β + historyLength β / historyBudget β)), by positivity⟩
    ⟨historyRadius β / 2, by linarith⟩).2 hphys'
  exact (hmsosRgSixClass_fat_transport hshape P
    ⟨70 / historyRadius β + 32 * (hmsosRgSixClassConstant *
      (historyThinThreshold β + historyLength β / historyBudget β)), by positivity⟩
    ⟨historyRadius β / 2, by linarith⟩).2 hfat'

/-- Rooted members of the transported source family inject into the
duplicate-free physical rooted witness carrier (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). This is the carrier bridge needed to transfer the source
six-class entropy estimate to generic RG patterns. -/
def hmsosRgSixClassRootedMap
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) :
    rgTorusRootedPatterns T root m (fun P =>
      P ∈ hmsosRgSixClassWitnessFamily K hK β T hT) →
      rootedMarkedWitnesses hmsosRgSixClassConstant β
        (hmsosRgShapePeriods T hT).1
        (hmsosRgShapePeriods T hT).2.1
        (hmsosRgShapePeriods T hT).2.2 m
        (rgQuotientVertexEquiv (hmsosRgShapePeriods_lattice T hT) root) := by
  classical
  intro P
  let p := hmsosRgShapePeriods T hT
  let hL := hmsosRgShapePeriods_lattice T hT
  let U := hmsosRgPattern T p.1 p.2.1 p.2.2 hL P.1.1
  have hblack : PeriodicBlackAnchored U := hmsosRgPattern_black T p.1 p.2.1 p.2.2 hL P.1.1
  have hfamily : periodicTilePattern p.1 p.2.1 p.2.2 U ∈
      markedWitnessFamily hmsosRgSixClassConstant β p.1 p.2.1 p.2.2 := by
    exact (mem_hmsosRgSixClassWitnessFamily K hK β T hT P.1).mp P.2.2.1
  have hsize : U.card = m := by
    calc
      U.card = rgTorusPatternSize P.1 := hmsosRgPattern_card T p.1 p.2.1 p.2.2 hL P.1.1
      _ = m := P.2.1
  have hroot : rgQuotientVertexEquiv hL root ∈
      periodicPatternSupport p.1 p.2.1 p.2.2 U := by
    rw [hmsosRgPattern_support]
    exact Finset.mem_image.mpr ⟨root, P.2.2.2, rfl⟩
  refine ⟨periodicTilePattern p.1 p.2.1 p.2.2 U,
    ?_, ?_, ?_⟩
  · change periodicTilePattern p.1 p.2.1 p.2.2 U ∈
      markedWitnessFamily hmsosRgSixClassConstant β p.1 p.2.1 p.2.2
    exact hfamily
  · rw [periodicTilePattern_card_black hblack, hsize]
  · simpa only [periodicTilePattern_support] using hroot

/-- The rooted source-family transport does not identify distinct generic
patterns, because both carrier maps are injective. -/
theorem hmsosRgSixClassRootedMap_injective
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) :
    Function.Injective (hmsosRgSixClassRootedMap K hK β T hT root m) := by
  intro P Q h
  apply Subtype.ext
  apply Subtype.ext
  let p := hmsosRgShapePeriods T hT
  let hL := hmsosRgShapePeriods_lattice T hT
  have htiles : hmsosRgPattern T p.1 p.2.1 p.2.2 hL P.1.1 =
      hmsosRgPattern T p.1 p.2.1 p.2.2 hL Q.1.1 := by
    apply periodicTilePattern_injective_black
      (hmsosRgPattern_black T p.1 p.2.1 p.2.2 hL P.1.1)
      (hmsosRgPattern_black T p.1 p.2.1 p.2.2 hL Q.1.1)
    exact congrArg Subtype.val h
  exact hmsosRgPattern_injective T p.1 p.2.1 p.2.2 hL htiles

/-- The rooted count of the generic six-class carrier is bounded by the
source count of actual patterns, with no presentation labels introduced. -/
theorem hmsosRgSixClassRootedCount_of_source
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ)
    (rate : ℝ)
    (hsource : Finite (rootedMarkedWitnesses hmsosRgSixClassConstant β
        (hmsosRgShapePeriods T hT).1
        (hmsosRgShapePeriods T hT).2.1
        (hmsosRgShapePeriods T hT).2.2 m
        (rgQuotientVertexEquiv (hmsosRgShapePeriods_lattice T hT) root)) ∧
      (Nat.card (rootedMarkedWitnesses hmsosRgSixClassConstant β
        (hmsosRgShapePeriods T hT).1
        (hmsosRgShapePeriods T hT).2.1
        (hmsosRgShapePeriods T hT).2.2 m
        (rgQuotientVertexEquiv (hmsosRgShapePeriods_lattice T hT) root)) : ℝ) ≤
        Real.exp (rate * (m : ℝ))) :
    ((rgTorusRootedPatterns T root m (fun P =>
      P ∈ hmsosRgSixClassWitnessFamily K hK β T hT)).ncard : ℝ) ≤
        Real.exp (rate * (m : ℝ)) := by
  let f := hmsosRgSixClassRootedMap K hK β T hT root m
  haveI : Finite (rootedMarkedWitnesses hmsosRgSixClassConstant β
      (hmsosRgShapePeriods T hT).1
      (hmsosRgShapePeriods T hT).2.1
      (hmsosRgShapePeriods T hT).2.2 m
      (rgQuotientVertexEquiv (hmsosRgShapePeriods_lattice T hT) root)) := hsource.1
  have hcard := Nat.card_le_card_of_injective f
    (hmsosRgSixClassRootedMap_injective K hK β T hT root m)
  rw [Nat.card_coe_set_eq] at hcard
  have hcardR : ((rgTorusRootedPatterns T root m (fun P =>
      P ∈ hmsosRgSixClassWitnessFamily K hK β T hT)).ncard : ℝ) ≤
        (Nat.card (rootedMarkedWitnesses hmsosRgSixClassConstant β
          (hmsosRgShapePeriods T hT).1
          (hmsosRgShapePeriods T hT).2.1
          (hmsosRgShapePeriods T hT).2.2 m
          (rgQuotientVertexEquiv (hmsosRgShapePeriods_lattice T hT) root)) : ℝ) := by
    exact_mod_cast hcard
  exact hcardR.trans hsource.2

/-- The rounded history radius is negligible compared with the square root
of the minimum marked size. This is the scale comparison that forces a
torus carrying a six-class pattern to be large enough for the periodic
rooted-count theorem (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
private theorem hmsosRgSixClass_radius_div_sqrtBudget_tendsto :
    Tendsto (fun β : ℝ => historyRadius β / Real.sqrt (historyBudget β))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun β : ℝ => 2 * β ^ (-(6 / 25 : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 6 / 25)
    simpa only [neg_neg, mul_zero] using h.const_mul 2
  apply squeeze_zero'
    (Filter.Eventually.of_forall fun β =>
      div_nonneg (by unfold historyRadius; positivity) (Real.sqrt_nonneg _))
    ?_ hpow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hR : historyRadius β ≤ 2 * β ^ (1 / 100 : ℝ) := by
    have hp : 1 ≤ β ^ (1 / 100 : ℝ) := Real.one_le_rpow hβ (by norm_num)
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ β ^ (1 / 100 : ℝ))
    change (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℝ) ≤ _
    linarith
  have hB : Real.sqrt β ≤ historyBudget β := by
    dsimp [historyBudget]
    exact Nat.le_ceil _
  have hsqrt : β ^ (1 / 4 : ℝ) ≤ Real.sqrt (historyBudget β) := by
    calc
      β ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt β) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le]
        norm_num
      _ ≤ Real.sqrt (historyBudget β) := Real.sqrt_le_sqrt hB
  have hden : 0 < Real.sqrt (historyBudget β) := by
    apply Real.sqrt_pos.mpr
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr hβpos) hB
  have hfrac : historyRadius β / Real.sqrt (historyBudget β) ≤
      2 * β ^ (-(6 / 25 : ℝ)) := by
    calc
      historyRadius β / Real.sqrt (historyBudget β) ≤
          (2 * β ^ (1 / 100 : ℝ)) / β ^ (1 / 4 : ℝ) :=
        (div_le_div_of_nonneg_right hR hden.le).trans
          (div_le_div_of_nonneg_left (by positivity)
            (Real.rpow_pos_of_pos hβpos _) hsqrt)
      _ = 2 * (β ^ (1 / 100 : ℝ) / β ^ (1 / 4 : ℝ)) := by ring
      _ = 2 * β ^ ((1 / 100 : ℝ) - (1 / 4 : ℝ)) := by
        rw [← Real.rpow_sub hβpos]
      _ = 2 * β ^ (-(6 / 25 : ℝ)) := by congr 1 <;> norm_num
  exact hfrac

private theorem hmsosRgSixClass_sizeConstant_pos
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    0 < hmsosRgMarkedSizeConstant K hK :=
  (Classical.choose_spec (hmsosRgMarked_uniform_patternSize_bound K hK)).1

private theorem hmsosRgSixClass_sizeConstant_spec
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (P : RGTorusPattern T) :
    (rgTorusPatternSize P : ℝ) ≤
      hmsosRgMarkedSizeConstant K hK * (T.scale : ℝ) ^ 2 := by
  apply (Classical.choose_spec (hmsosRgMarked_uniform_patternSize_bound K hK)).2
  simpa [hmsosRgAdmissible, hmsosRgAssemble] using hT

/-- Rooted-count rate for the exact marked family. Below the source entropy
threshold, use the uniform all-pattern animal count; above it, use the
vanishing six-class rate (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
def hmsosRgSixClassCountRate (C c K β₀ β : ℝ) : ℝ :=
  if β < β₀ then Real.log 729 else markedWitnessUniformRate C c K β

/-- Rooted count for the exact physical six-class family on the full
admissible β-range. The all-pattern animal bound handles the finite initial
temperature interval; the source six-class entropy estimate handles the
eventual interval. The torus correction is `shapeConstant / scale`, as in
the quotient-carrier statement (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem hmsosRgSixClassRootedCount_parameters
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ (C c β₁ : ℝ), 1 ≤ C ∧ 0 < c ∧
      Tendsto (hmsosRgSixClassCountRate C c hmsosRgSixClassConstant β₁) atTop (𝓝 0) ∧
      ∀ (β : ℝ) (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
          (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
          (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ),
          ((rgTorusRootedPatterns T root m (fun P =>
            P ∈ hmsosRgSixClassWitnessFamily K hK β T hT)).ncard : ℝ) ≤
            Real.exp ((hmsosRgSixClassCountRate C c hmsosRgSixClassConstant β₁ β +
              (hmsosRgAdmissible K hK).shapeConstant / (T.scale : ℝ)) * (m : ℝ)) := by
  obtain ⟨C, c, hC, hc, hrates⟩ := rootedMarkedWitnesses_uniformEntropy
  have hKmark : 0 ≤ hmsosRgSixClassConstant :=
    le_trans (by norm_num) hmsosRgSixClassConstant_ge_one
  obtain ⟨hrate, hcount⟩ := hrates hmsosRgSixClassConstant hKmark
  obtain ⟨βcount, hcount⟩ := Filter.eventually_atTop.mp hcount
  have hMpos : 0 < hmsosRgMarkedSizeConstant K hK :=
    hmsosRgSixClass_sizeConstant_pos K hK
  have hratio := hmsosRgSixClass_radius_div_sqrtBudget_tendsto
  have hratioEvent : ∀ᶠ β : ℝ in atTop,
      historyRadius β / Real.sqrt (historyBudget β) ≤
        c / (3 * Real.sqrt (hmsosRgMarkedSizeConstant K hK)) :=
    hratio.eventually (eventually_le_nhds (by positivity))
  obtain ⟨βratio, hratioEvent⟩ := Filter.eventually_atTop.mp hratioEvent
  let β₁ := max βcount βratio
  have hratePiece : Tendsto
      (hmsosRgSixClassCountRate C c hmsosRgSixClassConstant β₁) atTop (𝓝 0) := by
    apply hrate.congr'
    filter_upwards [eventually_ge_atTop β₁] with β hβ
    simp [hmsosRgSixClassCountRate, β₁, not_lt_of_ge hβ]
  refine ⟨C, c, β₁, hC, hc, hratePiece, ?_⟩
  intro β hβ T hT root m
  let D := hmsosRgAdmissible K hK
  let p := hmsosRgShapePeriods T hT
  let hL := hmsosRgShapePeriods_lattice T hT
  let Fam := rgTorusRootedPatterns T root m (fun P =>
    P ∈ hmsosRgSixClassWitnessFamily K hK β T hT)
  by_cases hlow : β < β₁
  · have hanimal := hmsosRgRootedPatternCount T p.1 p.2.1 p.2.2 hL root m
      (fun P => P ∈ hmsosRgSixClassWitnessFamily K hK β T hT)
    have hanimalR : (Fam.ncard : ℝ) ≤ (729 : ℝ) ^ m := by
      exact_mod_cast hanimal
    have hexp : Real.exp (Real.log 729 * (m : ℝ)) = (729 : ℝ) ^ m := by
      calc
        Real.exp (Real.log 729 * (m : ℝ)) =
            Real.exp ((m : ℝ) * Real.log 729) := by congr 1 <;> ring
        _ = Real.exp (Real.log 729) ^ m := Real.exp_nat_mul _ _
        _ = (729 : ℝ) ^ m := by rw [Real.exp_log (by norm_num)]
    have hshapeNonneg : 0 ≤ D.shapeConstant / (T.scale : ℝ) :=
      div_nonneg D.shapeConstant_pos.le (by exact_mod_cast T.scale.pos.le)
    have hlogNonneg : 0 ≤ Real.log 729 := Real.log_nonneg (by norm_num)
    have hsmall : Real.exp (Real.log 729 * (m : ℝ)) ≤
        Real.exp ((Real.log 729 + D.shapeConstant / (T.scale : ℝ)) * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        linarith)
    have hsmall' : (Fam.ncard : ℝ) ≤
        Real.exp ((Real.log 729 + D.shapeConstant / (T.scale : ℝ)) * (m : ℝ)) := by
      calc
        (Fam.ncard : ℝ) ≤ (729 : ℝ) ^ m := hanimalR
        _ = Real.exp (Real.log 729 * (m : ℝ)) := hexp.symm
        _ ≤ Real.exp ((Real.log 729 + D.shapeConstant / (T.scale : ℝ)) * (m : ℝ)) := hsmall
    simpa [Fam, hlow, hmsosRgSixClassCountRate, D] using hsmall'
  · have hβcut : β₁ ≤ β := le_of_not_gt hlow
    by_cases hFam : Fam.Nonempty
    · obtain ⟨P, hP⟩ := hFam
      have hPsize : historyBudget β ≤ (m : ℝ) := by
        have hs := hmsosRgSixClassWitnessFamily_size K hK β T hT P hP.2.1
        simpa only [hP.1] using hs
      have hPsystole : historyRadius β ≤ c * flatTorusSystole p.1 p.2.1 p.2.2 := by
        have hfatLower := hmsosRgSixClassWitnessFamily_size K hK β T hT P hP.2.1
        have hfatUpper := hmsosRgSixClass_sizeConstant_spec K hK T hT P
        have hbudgetUpper : historyBudget β ≤
            hmsosRgMarkedSizeConstant K hK * (p.1 : ℝ) ^ 2 := by
          have hmin : historyBudget β ≤ (rgTorusPatternSize P : ℝ) := hfatLower
          calc
            historyBudget β ≤ (rgTorusPatternSize P : ℝ) := hmin
            _ ≤ hmsosRgMarkedSizeConstant K hK * (T.scale : ℝ) ^ 2 := hfatUpper
            _ = hmsosRgMarkedSizeConstant K hK * (p.1 : ℝ) ^ 2 := by
              rw [← hmsosRgShapePeriods_scale T hT]
        have hnLower : Real.sqrt (historyBudget β) ≤
            Real.sqrt (hmsosRgMarkedSizeConstant K hK) * (p.1 : ℝ) := by
          have hs := Real.sqrt_le_sqrt hbudgetUpper
          have hn : 0 ≤ (p.1 : ℝ) := Nat.cast_nonneg _
          rw [Real.sqrt_mul hMpos.le, Real.sqrt_sq_eq_abs, abs_of_nonneg hn] at hs
          exact hs
        have hRscaled : historyRadius β ≤
            (c / (3 * Real.sqrt (hmsosRgMarkedSizeConstant K hK))) *
              Real.sqrt (historyBudget β) := by
          have hrat := hratioEvent β ((le_max_right βcount βratio).trans hβcut)
          have hsqrtB : 0 < Real.sqrt (historyBudget β) := by
            have hb : 0 < β := D.beta_positive β hβ
            unfold historyBudget
            positivity
          have hh := mul_le_mul_of_nonneg_right hrat hsqrtB.le
          rw [div_mul_cancel₀ _ hsqrtB.ne'] at hh
          exact hh
        have hRle : historyRadius β ≤ (c / 3) * (p.1 : ℝ) := by
          calc
            historyRadius β ≤
                (c / (3 * Real.sqrt (hmsosRgMarkedSizeConstant K hK))) *
                  Real.sqrt (historyBudget β) := hRscaled
            _ ≤ (c / (3 * Real.sqrt (hmsosRgMarkedSizeConstant K hK))) *
                  (Real.sqrt (hmsosRgMarkedSizeConstant K hK) * (p.1 : ℝ)) :=
                mul_le_mul_of_nonneg_left hnLower (by positivity)
            _ = (c / 3) * (p.1 : ℝ) := by field_simp [ne_of_gt hMpos]
        have hsys := flatTorusSystole_ge_third p.1 p.2.1 p.2.2
        calc
          historyRadius β ≤ (c / 3) * (p.1 : ℝ) := hRle
          _ = c * ((p.1 : ℝ) / 3) := by ring
          _ ≤ c * flatTorusSystole p.1 p.2.1 p.2.2 :=
            mul_le_mul_of_nonneg_left hsys hc.le
      have hmpos : 0 < m := by
        have hcard : 0 < rgTorusPatternSize P := Finset.card_pos.mpr P.2.1
        rw [hP.1] at hcard
        exact hcard
      let spos : ℕ+ := ⟨m, hmpos⟩
      have hsource := hcount β ((le_max_left βcount βratio).trans hβcut)
        p.1 p.2.1 p.2.2 spos (rgQuotientVertexEquiv hL root) hPsystole
        (by simpa [spos] using hPsize)
      have hsource' : Finite (rootedMarkedWitnesses hmsosRgSixClassConstant β
          p.1 p.2.1 p.2.2 m (rgQuotientVertexEquiv hL root)) ∧
          (Nat.card (rootedMarkedWitnesses hmsosRgSixClassConstant β
            p.1 p.2.1 p.2.2 m (rgQuotientVertexEquiv hL root)) : ℝ) ≤
            Real.exp (markedWitnessUniformRate C c hmsosRgSixClassConstant β * (m : ℝ)) := by
        simpa [spos] using hsource
      have hrootCount := hmsosRgSixClassRootedCount_of_source K hK β T hT root m
        (markedWitnessUniformRate C c hmsosRgSixClassConstant β) hsource'
      have hshapeNonneg : 0 ≤ D.shapeConstant / (T.scale : ℝ) :=
        div_nonneg D.shapeConstant_pos.le (by exact_mod_cast T.scale.pos.le)
      have hrateLE : markedWitnessUniformRate C c hmsosRgSixClassConstant β ≤
          markedWitnessUniformRate C c hmsosRgSixClassConstant β +
            D.shapeConstant / (T.scale : ℝ) := by linarith
      have hlarge := hrootCount.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hrateLE (Nat.cast_nonneg _)))
      simpa [hmsosRgSixClassCountRate, β₁, not_lt_of_ge hβcut, D] using hlarge
    · have hzero : Fam = ∅ := by
        ext P
        constructor
        · intro hP
          exact False.elim (hFam ⟨P, hP⟩)
        · intro hP
          exact False.elim (by simpa using hP)
      simp [Fam, hzero]
      exact Real.exp_nonneg _

end
end TiltedIsing.Impl.RG

/-!
## Carrier statement — `hmsosRgSixClassWitnessFamily`

```lean
@[expose] def hmsosRgSixClassWitnessFamily
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori) :
    Finset (RGTorusPattern T)
```

* Fixed compact slope range and allowed generic torus: `K`, `hK`, `T`, and `hT`.
* Each inverse temperature and source period tuple: `β` and the extracted `hmsosRgShapePeriods T hT`.
* Connected patterns with at least `Bβ` tiles admitting the six-class representation: the membership predicate is exactly `markedWitnessFamily hmsosRgSixClassConstant` after decoding with `hmsosRgPattern` and `periodicTilePattern`.
* Duplicates removed: the family is a `Finset` of actual `RGTorusPattern`s; existential presentations do not label members.
* Fixed enlarged constant: `hmsosRgSixClassConstant`, chosen once from `hmsosRgInput_checkMarked` before β and the periods; the same constant gives both coefficient and reconstruction containments in the source statement.
* Geometric reconstruction witnesses and fat coefficient patterns: both are contained by the two clauses of `markedWitnessFamily_complete`, under its large-β and radius/systole conditions.

The original `markedWitnessFamily` lives on unordered physical quotient edges, whereas `RGTorusPattern` stores black-anchored direction labels. The `hmsosRgPattern` decoding is the explicit carrier map; therefore the source family cannot be used verbatim as a Lean type on the generic carrier.
-/

/-!
## `hmsosRgSixClassRootedCount_parameters`

```lean
theorem hmsosRgSixClassRootedCount_parameters
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ (C c β₁ : ℝ), 1 ≤ C ∧ 0 < c ∧
      Tendsto (hmsosRgSixClassCountRate C c hmsosRgSixClassConstant β₁) atTop (𝓝 0) ∧
      ∀ (β : ℝ) (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
          (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
          (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ),
          ((rgTorusRootedPatterns T root m (fun P =>
            P ∈ hmsosRgSixClassWitnessFamily K hK β T hT)).ncard : ℝ) ≤
            Real.exp ((hmsosRgSixClassCountRate C c hmsosRgSixClassConstant β₁ β +
              (hmsosRgAdmissible K hK).shapeConstant / (T.scale : ℝ)) * (m : ℝ))
```

* Compact slope range: theorem parameters `K` and `hK`.
* Absolute entropy constants and source threshold: existential witnesses `C`, `c`, `β₁`, followed by `1 ≤ C` and `0 < c`.
* Vanishing eventual marked entropy rate: the `Tendsto` conjunct for `hmsosRgSixClassCountRate`.
* Every admissible inverse temperature and generic torus: binders `β`, `hβ`, `T`, and `hT`.
* Every quotient root and size: binders `root` and `m`.
* Rooted count of the duplicate-free six-class family: the left side uses exactly `hmsosRgSixClassWitnessFamily`.
* Entropy with finite-torus correction: the right side adds `shapeConstant / scale` to the entropy rate before multiplying by `m` and exponentiating.
* Full beta range: the generic `729^m` animal bound supplies the initial-temperature rate, and the source six-class entropy estimate supplies the eventual rate.
-/

end

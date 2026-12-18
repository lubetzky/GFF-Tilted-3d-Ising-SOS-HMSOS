-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryReferencePatches
public import TiltedIsing.Impl.Sos.PlanarHistoryFamilyTransport
public import TiltedIsing.Impl.Sos.PlanarHistoryEnlargement
public import TiltedIsing.Impl.Interface.GraphSurfaceFootprint
public import TiltedIsing.Impl.Sos.PlanarHistoryCoefficient
public import TiltedIsing.Impl.Sos.ColumnCarrierPlanarComponent

/-! # Component deletion for finite planar histories

See the proof of Lemma 3.16 [`lem:sos-carried-components`]; §6.4 [`sec:sos-physical-limit`]. This file develops the
finite-family patch operation used to retain separated planar components.
The intermediate construction is independent of any torus realization.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- A finite separated family patched over its common planar reference.
On a fiber meeting a member's actual support, the whole member fiber is
copied; elsewhere the reference fiber is retained. -/
def sosPlanarPatchFamily (i : Fin 3) (τ : Cube → Bool)
    (F : Finset (SosFinitePlanarDefect i τ)) (c : Cube) : Bool := by
  classical
  let q := axisPlanePoint i c
  exact if h : ∃ d, d ∈ F ∧ q ∈ axisDefectSupport i d.1.1 τ then
    (Classical.choose h).1.1 c else τ c

/-- Distinct separated planar defects cannot have the same support square. -/
theorem sosPlanarPatchFamily_member_unique {i : Fin 3} {τ : Cube → Bool}
    {F : Finset (SosFinitePlanarDefect i τ)} (hF : SosFinitePlanarSeparated F)
    {d e : SosFinitePlanarDefect i τ} (hd : d ∈ F) (he : e ∈ F)
    {q : Square} (hq : q ∈ axisDefectSupport i d.1.1 τ)
    (hr : q ∈ axisDefectSupport i e.1.1 τ) : d = e := by
  by_contra hne
  exact (hF d hd e he hne q hq q hr) (Or.inl rfl)

/-- The family patch uses every selected member on its support. -/
theorem sosPlanarPatchFamily_eq_on_member {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (SosFinitePlanarDefect i τ)) (hF : SosFinitePlanarSeparated F)
    (d : SosFinitePlanarDefect i τ) (hd : d ∈ F) (c : Cube)
    (hc : axisPlanePoint i c ∈ axisDefectSupport i d.1.1 τ) :
    sosPlanarPatchFamily i τ F c = d.1.1 c := by
  classical
  unfold sosPlanarPatchFamily
  have hq : ∃ e, e ∈ F ∧ axisPlanePoint i c ∈ axisDefectSupport i e.1.1 τ :=
    ⟨d, hd, hc⟩
  rw [dif_pos hq]
  have heq : Classical.choose hq = d :=
    sosPlanarPatchFamily_member_unique hF (Classical.choose_spec hq).1 hd
      (Classical.choose_spec hq).2 hc
  rw [heq]

/-- The family patch uses the reference off every selected support. -/
theorem sosPlanarPatchFamily_eq_off_support {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (SosFinitePlanarDefect i τ)) (c : Cube)
    (hc : ∀ d ∈ F, axisPlanePoint i c ∉ axisDefectSupport i d.1.1 τ) :
    sosPlanarPatchFamily i τ F c = τ c := by
  classical
  unfold sosPlanarPatchFamily
  have hnone : ¬ ∃ d, d ∈ F ∧ axisPlanePoint i c ∈ axisDefectSupport i d.1.1 τ := by
    rintro ⟨d, hd, hq⟩
    exact hc d hd hq
  rw [dif_neg hnone]

/-- The finite family patch is an actual finite modification of its reference. -/
theorem sosPlanarPatchFamily_finite {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (SosFinitePlanarDefect i τ)) :
    {c | sosPlanarPatchFamily i τ F c ≠ τ c}.Finite := by
  have hU : (⋃ d : ↥F, {c | d.1.1.1 c ≠ τ c}).Finite :=
    Set.finite_iUnion fun d => d.1.1.2
  apply hU.subset
  intro c hc
  by_contra hn
  have hcfg : ∀ d ∈ F, d.1.1 c = τ c := by
    intro d hd
    by_contra hne
    have hmem : c ∈ ⋃ d : ↥F, {c | d.1.1.1 c ≠ τ c} := by
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      exact ⟨⟨d, hd⟩, hne⟩
    exact hn hmem
  have hpatch : sosPlanarPatchFamily i τ F c = τ c := by
    classical
    by_cases h : ∃ d, d ∈ F ∧ axisPlanePoint i c ∈ axisDefectSupport i d.1.1 τ
    · rw [sosPlanarPatchFamily, dif_pos h]
      exact hcfg (Classical.choose h) (Classical.choose_spec h).1
    · simpa [sosPlanarPatchFamily, h]
  exact hc hpatch

/-- Sorting one coordinate after patching a separated family gives the common
sorted reference, provided each member has that same inverse-step image. -/
theorem sosPlanarPatchFamily_tetris {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (SosFinitePlanarDefect i τ)) (hF : SosFinitePlanarSeparated F)
    (hτ : tetris i τ = τ)
    (hD : ∀ d ∈ F, tetris i d.1.1 = τ) :
    tetris i (sosPlanarPatchFamily i τ F) = τ := by
  funext c
  change sorted (fiber i (sosPlanarPatchFamily i τ F) c) (cubeCoord c i) = τ c
  by_cases hq : ∃ d, d ∈ F ∧ axisPlanePoint i c ∈ axisDefectSupport i d.1.1 τ
  · obtain ⟨d, hd, hds⟩ := hq
    have hf : fiber i (sosPlanarPatchFamily i τ F) c = fiber i d.1.1 c := by
      funext z
      have hplane : axisPlanePoint i (setCubeCoord c i z) = axisPlanePoint i c := by
        fin_cases i <;> rfl
      exact sosPlanarPatchFamily_eq_on_member F hF d hd (setCubeCoord c i z) (hplane ▸ hds)
    rw [hf]
    exact congrFun (hD d hd) c
  · have hf : fiber i (sosPlanarPatchFamily i τ F) c = fiber i τ c := by
      funext z
      have hplane : axisPlanePoint i (setCubeCoord c i z) = axisPlanePoint i c := by
        fin_cases i <;> rfl
      apply sosPlanarPatchFamily_eq_off_support
      intro d hd hds
      exact hq ⟨d, hd, hplane.symm ▸ hds⟩
    rw [hf]
    exact congrFun hτ c

/-- A separated family patch preserves any antitone coordinate shared by the
reference and all its members. -/
theorem sosPlanarPatchFamily_antitone {i j : Fin 3} {τ : Cube → Bool}
    (F : Finset (SosFinitePlanarDefect i τ)) (hF : SosFinitePlanarSeparated F)
    (hτ : AntitoneIn j τ)
    (hD : ∀ d ∈ F, AntitoneIn j d.1.1) :
    AntitoneIn j (sosPlanarPatchFamily i τ F) := by
  intro c
  let c' := stepCube c j
  have hstep : c' = c + TiltedIsing.unitVec j := by
    fin_cases j <;> ext <;> simp [c', stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
  have hrel : axisPlanePoint i c = axisPlanePoint i c' ∨
      SqStarAdj (axisPlanePoint i c) (axisPlanePoint i c') := by
    subst c'
    simpa [hstep] using axisBondColumns_related i (c,j)
  have hanti (d : SosFinitePlanarDefect i τ) (hd : d ∈ F) := hD d hd c
  by_cases hq : ∃ d, d ∈ F ∧ axisPlanePoint i c ∈ axisDefectSupport i d.1.1 τ
  · obtain ⟨d, hd, hds⟩ := hq
    by_cases hr : ∃ e, e ∈ F ∧ axisPlanePoint i c' ∈ axisDefectSupport i e.1.1 τ
    · obtain ⟨e, he, hes⟩ := hr
      have hde : d = e := by
        by_contra hne
        exact hF d hd e he hne (axisPlanePoint i c) hds
          (axisPlanePoint i c') hes hrel
      subst e
      rw [sosPlanarPatchFamily_eq_on_member F hF d hd c hds,
        sosPlanarPatchFamily_eq_on_member F hF d hd c' hes]
      exact hanti d hd
    · have hdOff : d.1.1 c' = τ c' :=
        planarHistory_eq_off_support i d.1.1 τ c' (by
          intro hc'
          exact hr ⟨d, hd, hc'⟩)
      rw [sosPlanarPatchFamily_eq_on_member F hF d hd c hds,
        sosPlanarPatchFamily_eq_off_support F c' (by
          intro e he heq
          exact hr ⟨e, he, heq⟩)]
      rw [← hdOff]
      exact hanti d hd
  · by_cases hr : ∃ e, e ∈ F ∧ axisPlanePoint i c' ∈ axisDefectSupport i e.1.1 τ
    · obtain ⟨e, he, hes⟩ := hr
      have heOff : e.1.1 c = τ c :=
        planarHistory_eq_off_support i e.1.1 τ c (by
          intro hc
          exact hq ⟨e, he, hc⟩)
      rw [sosPlanarPatchFamily_eq_off_support F c (by
          intro d hd hc
          exact hq ⟨d, hd, hc⟩),
        sosPlanarPatchFamily_eq_on_member F hF e he c' hes]
      rw [← heOff]
      exact hanti e he
    · rw [sosPlanarPatchFamily_eq_off_support F c (by
          intro d hd hc
          exact hq ⟨d, hd, hc⟩),
        sosPlanarPatchFamily_eq_off_support F c' (by
          intro d hd hc
          exact hr ⟨d, hd, hc⟩)]
      exact hτ c

/-- The selected-family patch satisfies both source realization clauses. -/
theorem sosPlanarPatchFamily_realizes {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (SosFinitePlanarDefect i τ)) (hF : SosFinitePlanarSeparated F) :
    SosFinitePlanarRealizes F (sosPlanarPatchFamily i τ F) := by
  constructor
  · intro d hd c hc
    exact sosPlanarPatchFamily_eq_on_member F hF d hd c hc
  · intro c hc
    exact sosPlanarPatchFamily_eq_off_support F c hc

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- A changed cube in a separated-family patch belongs to one member's
transverse support. -/
theorem planarPatch_changed_spin_support (i : Fin 3) (τ : Cube → Bool)
    (F : Finset (SosFinitePlanarDefect i τ))
    (hF : SosFinitePlanarSeparated F) (c : Cube)
    (hc : sosPlanarPatchFamily i τ F c ≠ τ c) :
    ∃ d ∈ F, axisPlanePoint i c ∈ axisDefectSupport i d.1.1 τ := by
  by_contra hn
  push_neg at hn
  exact hc (sosPlanarPatchFamily_eq_off_support F c hn)

/-- The canonical family patch is the unique full realization of its family. -/
theorem sosPlanarPatchFamily_eq_of_realizes {i : Fin 3} {τ σ : Cube → Bool}
    (F : Finset (SosFinitePlanarDefect i τ)) (hF : SosFinitePlanarSeparated F)
    (hp : SosFinitePlanarRealizes F σ) :
    sosPlanarPatchFamily i τ F = σ := by
  funext c
  by_cases hq : ∃ d ∈ F, axisPlanePoint i c ∈ axisDefectSupport i d.1.1 τ
  · obtain ⟨d, hd, hds⟩ := hq
    rw [sosPlanarPatchFamily_eq_on_member F hF d hd c hds]
    exact (hp.1 d hd c hds).symm
  · have hnone : ∀ d ∈ F, axisPlanePoint i c ∉ axisDefectSupport i d.1.1 τ := by
      intro d hd hds
      exact hq ⟨d, hd, hds⟩
    exact (sosPlanarPatchFamily_eq_off_support F c hnone).trans (hp.2 c hnone).symm

/-- Removing family members that do not change the tested cube preserves the
patch value, provided every changing member is retained. -/
theorem sosPlanarPatchFamily_eq_of_changesRetained {i : Fin 3} {τ : Cube → Bool}
    (F G : Finset (SosFinitePlanarDefect i τ))
    (hF : SosFinitePlanarSeparated F) (hG : SosFinitePlanarSeparated G)
    (hGF : G ⊆ F) (c : Cube)
    (hkeep : ∀ d ∈ F, d.1.1 c ≠ τ c → d ∈ G) :
    sosPlanarPatchFamily i τ G c = sosPlanarPatchFamily i τ F c := by
  by_cases hchange : sosPlanarPatchFamily i τ F c = τ c
  · rw [hchange]
    by_contra hne
    obtain ⟨d, hd, hds⟩ := planarPatch_changed_spin_support  i τ G hG c hne
    have hdchange : d.1.1 c ≠ τ c := by
      rw [sosPlanarPatchFamily_eq_on_member G hG d hd c hds] at hne
      exact hne
    have hdeq := sosPlanarPatchFamily_eq_on_member F hF d (hGF hd) c hds
    have hFchange : sosPlanarPatchFamily i τ F c ≠ τ c := by
      rw [hdeq]
      exact hdchange
    exact hFchange hchange
  · obtain ⟨d, hd, hds⟩ := planarPatch_changed_spin_support i τ F hF c hchange
    have hdchange : d.1.1 c ≠ τ c := by
      rw [sosPlanarPatchFamily_eq_on_member F hF d hd c hds] at hchange
      exact hchange
    have hdG := hkeep d hd hdchange
    rw [sosPlanarPatchFamily_eq_on_member G hG d hdG c hds,
      sosPlanarPatchFamily_eq_on_member F hF d hd c hds]

/-- Along consecutive squares, an interval covered by supports of a separated
finite planar family belongs to one member. -/
theorem planarSeparated_interval_one_member {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (SosFinitePlanarDefect i τ)) (hF : SosFinitePlanarSeparated F)
    (v : ℤ → Square) (a b : ℤ) (hab : a < b)
    (hadj : ∀ k, SqStarAdj (v k) (v (k + 1)))
    (hcover : ∀ k, a ≤ k → k < b →
      ∃ d ∈ F, v k ∈ axisDefectSupport i d.1.1 τ) :
    ∃ d ∈ F, ∀ k, a ≤ k → k < b → v k ∈ axisDefectSupport i d.1.1 τ := by
  obtain ⟨d, hd, hda⟩ := hcover a le_rfl hab
  refine ⟨d, hd, ?_⟩
  intro k hk
  induction k, hk using Int.leInduction with
  | base => exact fun _ => hda
  | succ k hk ih =>
    intro hkb
    obtain ⟨e, he, hke⟩ := hcover (k + 1) (by omega) hkb
    have hed : e = d := by
      by_contra hne
      exact hF d hd e he (Ne.symm hne) (v k) (ih (by omega))
        (v (k + 1)) hke (Or.inr (hadj k))
    simpa [hed] using hke

/-- Every isolated outer defect inherits the transverse order of the patched
intermediate: at a support boundary the other outer members cannot be
adjacent, so the patch and the reference have the same boundary value. -/
theorem outerDefect_antitoneOne (h : SosFinitePlanarHistory φ) (d : h.OuterDefect) :
    AntitoneIn 1 d.1.1.1 := by
  intro c
  let c' := stepCube c 1
  let q := axisPlanePoint 0 c
  let r := axisPlanePoint 0 c'
  have hstep : c' = c + TiltedIsing.unitVec 1 := by
    ext <;> simp [c', stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
  have hrel : q = r ∨ SqStarAdj q r := by
    simpa [q, r, c', hstep] using axisBondColumns_related 0 (c, (1 : Fin 3))
  by_cases hq : q ∈ axisDefectSupport 0 d.1.1.1 φ.spin
  · by_cases hr : r ∈ axisDefectSupport 0 d.1.1.1 φ.spin
    · have h₀ := h.outerPatch.1 d.1 d.2 c hq
      have h₁ := h.outerPatch.1 d.1 d.2 c' hr
      calc
        d.1.1.1 c' = h.intermediate.1 c' := h₁.symm
        _ ≤ h.intermediate.1 c := h.spinConstraints.2.2.1 c
        _ = d.1.1.1 c := h₀
    · have hno : ∀ e ∈ h.outerDefects,
          r ∉ axisDefectSupport 0 e.1.1 φ.spin := by
        intro e he hes
        by_cases heq : e = d.1
        · subst e
          exact hr hes
        · exact (h.outerSeparated d.1 d.2 e he (fun hde => heq hde.symm)
            q hq r hes) hrel
      have hH : h.intermediate.1 c' = φ.spin c' := h.outerPatch.2 c' hno
      have hd : d.1.1.1 c' = φ.spin c' :=
        planarHistory_eq_off_support 0 d.1.1.1 φ.spin c' hr
      have h₀ := h.outerPatch.1 d.1 d.2 c hq
      calc
        d.1.1.1 c' = φ.spin c' := hd
        _ = h.intermediate.1 c' := hH.symm
        _ ≤ h.intermediate.1 c := h.spinConstraints.2.2.1 c
        _ = d.1.1.1 c := h₀
  · by_cases hr : r ∈ axisDefectSupport 0 d.1.1.1 φ.spin
    · have hno : ∀ e ∈ h.outerDefects,
          q ∉ axisDefectSupport 0 e.1.1 φ.spin := by
        intro e he hes
        by_cases heq : e = d.1
        · subst e
          exact hq hes
        · exact (h.outerSeparated e he d.1 d.2 heq q hes r hr) hrel
      have hH : h.intermediate.1 c = φ.spin c := h.outerPatch.2 c hno
      have hd : d.1.1.1 c = φ.spin c :=
        planarHistory_eq_off_support 0 d.1.1.1 φ.spin c hq
      have h₁ := h.outerPatch.1 d.1 d.2 c' hr
      calc
        d.1.1.1 c' = h.intermediate.1 c' := h₁.symm
        _ ≤ h.intermediate.1 c := h.spinConstraints.2.2.1 c
        _ = φ.spin c := hH
        _ = d.1.1.1 c := hd.symm
    · have h₀ := planarHistory_eq_off_support 0 d.1.1.1 φ.spin c hq
      have h₁ := planarHistory_eq_off_support 0 d.1.1.1 φ.spin c' hr
      rw [h₀, h₁]
      exact (planarHistory_reference_orders φ).2.1 c

/-- A changed direction-one column of the intermediate has one outer creator;
the creator's new top dot is carried by the same outer defect. -/
theorem outerPatch_innerColumn_creator (h : SosFinitePlanarHistory φ)
    (v : Square)
    (hne : charge (axisDefectSupport.axisFiber 1 h.intermediate.1 v) ≠
      charge (axisDefectSupport.axisFiber 1 φ.spin v)) :
    ∃ d ∈ h.outerDefects,
      (∀ k, h.intermediate.1 (axisColumnCube 1 v k) ≠ φ.spin (axisColumnCube 1 v k) →
        axisPlanePoint 0 (axisColumnCube 1 v k) ∈ axisDefectSupport 0 d.1.1 φ.spin) ∧
      axisColumnDot 1 v (charge (axisDefectSupport.axisFiber 1 h.intermediate.1 v)) ∈
        orientedReferenceFaces d.1.1 \ orientedReferenceFaces φ.spin := by
  let top := fun w : Square => charge (axisDefectSupport.axisFiber 1 h.intermediate.1 w)
  let ref := fun w : Square => charge (axisDefectSupport.axisFiber 1 φ.spin w)
  have hH := axisHeightGraph_of_antitone 1 h.intermediate.1
    h.spinConstraints.2.2.1 (planarHistory_state_ends h.intermediate 1 (φ.ends 1))
  have hφ := axisHeightGraph_of_antitone 1 φ.spin
    (planarHistory_reference_orders φ).2.1 (φ.ends 1)
  let a := min (top v) (ref v)
  let b := max (top v) (ref v)
  have hab : a < b := by dsimp [a, b, top, ref]; omega
  let squares (k : ℤ) := axisPlanePoint 0 (axisColumnCube 1 v k)
  have hAdjacent (k : ℤ) : SqStarAdj (squares k) (squares (k + 1)) := by
    change ((k, v.2) ≠ (k + 1, v.2) ∧
      max (Int.natAbs (k - (k + 1))) (Int.natAbs (v.2 - v.2)) = 1)
    constructor
    · intro he
      have := congrArg Prod.fst he
      omega
    · have hk : k - (k + 1) = -1 := by omega
      simp [hk]
  have hcover (k : ℤ) (hka : a ≤ k) (hkb : k < b) :
      ∃ d ∈ h.outerDefects, squares k ∈ axisDefectSupport 0 d.1.1 φ.spin := by
    have hchange : h.intermediate.1 (axisColumnCube 1 v k) ≠
        φ.spin (axisColumnCube 1 v k) := by
      exact (axisHeightGraph_spin_ne_iff 1 h.intermediate.1 φ.spin top ref
        hH hφ v k).mpr (by dsimp [a, b] at hka hkb ⊢; exact ⟨hka, hkb⟩)
    have hs : squares k ∈ axisDefectSupport 0 h.intermediate.1 φ.spin := by
      rw [axisDefectSupport_eq_changedCube_image]
      exact ⟨axisColumnCube 1 v k, hchange, by simp [squares]⟩
    obtain ⟨d, hd, hds⟩ := (planarHistory_patch_support_iff 0 φ.spin
      h.intermediate.1 h.outerDefects h.outerPatch (squares k)).mp hs
    exact ⟨d, hd, by simpa using hds⟩
  obtain ⟨d, hd, hdall⟩ := planarSeparated_interval_one_member
    h.outerDefects h.outerSeparated squares a b hab hAdjacent hcover
  let dTop := fun w : Square => charge (axisDefectSupport.axisFiber 1 d.1.1 w)
  have hdGraph := axisHeightGraph_of_antitone 1 d.1.1
    (h.outerDefect_antitoneOne ⟨d, hd⟩)
    (planarHistory_state_ends d.1 1 (φ.ends 1))
  have hmember (k : ℤ) (hka : a ≤ k) (hkb : k < b) :
      d.1.1 (axisColumnCube 1 v k) = h.intermediate.1 (axisColumnCube 1 v k) := by
    have hs := hdall k hka hkb
    simpa [squares] using (h.outerPatch.1 d hd (axisColumnCube 1 v k) hs).symm
  have htopEq : dTop v = top v := by
    by_cases htr : top v < ref v
    · have hAt : d.1.1 (axisColumnCube 1 v (top v)) = false := by
        have hh := hmember (top v) (by simp [a, htr]) (by simp [b, htr])
        rw [hH v (top v)] at hh
        simpa [top, axisColumnCube] using hh
      have hle : dTop v ≤ top v := by
        by_contra hn'
        have htrue : d.1.1 (axisColumnCube 1 v (top v)) = true := by
          rw [hdGraph v (top v)]
          have hlt : top v < dTop v := by omega
          simp [dTop, hlt]
        exact Bool.false_ne_true (hAt.symm.trans htrue)
      have hge : top v ≤ dTop v := by
        by_contra hn'
        have hval : d.1.1 (axisColumnCube 1 v (top v - 1)) = false := by
          rw [hdGraph v (top v - 1)]
          have hle' : dTop v ≤ top v - 1 := by omega
          have hnot' : ¬ (top v - 1 < dTop v) := by omega
          simp [dTop, hnot']
        have hs : squares (top v - 1) ∈ axisDefectSupport 0 d.1.1 φ.spin := by
          rw [axisDefectSupport_eq_changedCube_image]
          refine ⟨axisColumnCube 1 v (top v - 1), ?_, by simp [squares]⟩
          change d.1.1 (axisColumnCube 1 v (top v - 1)) ≠
            φ.spin (axisColumnCube 1 v (top v - 1))
          rw [hval, hφ v (top v - 1)]
          have hlt : top v - 1 < ref v := by omega
          simp [ref, hlt]
        have hh := h.outerPatch.1 d hd _ hs
        have htrue : h.intermediate.1 (axisColumnCube 1 v (top v - 1)) = true := by
          rw [hH v (top v - 1)]
          simp [top]
        rw [hval] at hh
        exact Bool.false_ne_true (hh.symm.trans htrue)
      exact le_antisymm hle hge
    · have hrt : ref v < top v := by omega
      have hAt : d.1.1 (axisColumnCube 1 v (top v - 1)) = true := by
        have hh := hmember (top v - 1) (by simp [a, hrt]) (by simp [b, hrt])
        rw [hH v (top v - 1)] at hh
        simpa [top, axisColumnCube] using hh
      have hge : top v ≤ dTop v := by
        by_contra hn'
        have hfalse : d.1.1 (axisColumnCube 1 v (top v - 1)) = false := by
          rw [hdGraph v (top v - 1)]
          have hle' : dTop v ≤ top v - 1 := by omega
          have hnot' : ¬ (top v - 1 < dTop v) := by omega
          simp [dTop, hnot']
        exact Bool.false_ne_true (hfalse.symm.trans hAt)
      have hle : dTop v ≤ top v := by
        by_contra hn'
        have hs : squares (top v) ∈ axisDefectSupport 0 d.1.1 φ.spin := by
          rw [axisDefectSupport_eq_changedCube_image]
          refine ⟨axisColumnCube 1 v (top v), ?_, by simp [squares]⟩
          change d.1.1 (axisColumnCube 1 v (top v)) ≠
            φ.spin (axisColumnCube 1 v (top v))
          rw [hdGraph v (top v), hφ v (top v)]
          have hlt : top v < dTop v := by omega
          have hnot : ¬ (top v < ref v) := by omega
          simp [dTop, ref, hlt, hnot]
        have hh := h.outerPatch.1 d hd _ hs
        have hfalse : h.intermediate.1 (axisColumnCube 1 v (top v)) = false := by
          rw [hH v (top v)]
          simp [top]
        have htrue : d.1.1 (axisColumnCube 1 v (top v)) = true := by
          rw [hdGraph v (top v)]
          have hlt : top v < dTop v := by omega
          simp [dTop, hlt]
        rw [htrue] at hh
        exact Bool.false_ne_true (hfalse.symm.trans hh)
      exact le_antisymm hle hge
  have hdot := axisColumnDot_mem 1 h.intermediate.1 top hH Set.univ v (Set.mem_univ v)
  have hdotD : axisColumnDot 1 v (top v) ∈ orientedReferenceFaces d.1.1 := by
    apply (axisColumnDot_mem_iff 1 d.1.1 dTop hdGraph v (top v)).mpr
    exact htopEq.symm
  have hnot : axisColumnDot 1 v (top v) ∉ orientedReferenceFaces φ.spin := by
    intro hq
    have heq := (axisColumnDot_mem_iff 1 φ.spin ref hφ v (top v)).mp hq
    exact hne (by simpa [top, ref] using heq)
  refine ⟨d, hd, ?_, ⟨hdotD, hnot⟩⟩
  intro k hk
  have hk' := (axisHeightGraph_spin_ne_iff 1 h.intermediate.1 φ.spin top ref
    hH hφ v k).mp hk
  exact hdall k hk'.1 hk'.2

/-- An outer defect changing a cube on the two-square neighborhood of an
inner defect is in the same physical overlap component. The intermediate
top dot is the common carried face. -/
theorem outerDefect_innerNeighborhood_same_component
    (h : SosFinitePlanarHistory φ) (g : h.InnerDefect) (a : h.OuterDefect)
    (c : Cube)
    (hc : axisPlanePoint 1 c ∈ nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1))
    (ha : a.1.1.1 c ≠ φ.spin c) :
    h.overlapGraph.connectedComponentMk (Sum.inl a) =
      h.overlapGraph.connectedComponentMk (Sum.inr g) := by
  let v := axisPlanePoint 1 c
  let top := fun w : Square => charge (axisDefectSupport.axisFiber 1 h.intermediate.1 w)
  let ref := fun w : Square => charge (axisDefectSupport.axisFiber 1 φ.spin w)
  have hH := axisHeightGraph_of_antitone 1 h.intermediate.1
    h.spinConstraints.2.2.1 (planarHistory_state_ends h.intermediate 1 (φ.ends 1))
  have hφ := axisHeightGraph_of_antitone 1 φ.spin
    (planarHistory_reference_orders φ).2.1 (φ.ends 1)
  have hchange : h.intermediate.1 c ≠ φ.spin c := by
    have hs : axisPlanePoint 0 c ∈ axisDefectSupport 0 a.1.1.1 φ.spin :=
      axisDefectSupport_of_spin_ne 0 _ _ c ha
    have hp := h.outerPatch.1 a.1 a.2 c hs
    intro heq
    exact ha (hp.symm.trans heq)
  have he : axisColumnCube 1 v (cubeCoord c 1) = c := by
    exact axisColumnCube_eta 1 c
  have hHc : h.intermediate.1 c = decide (cubeCoord c 1 < top v) := by
    rw [← he]
    exact hH v (cubeCoord c 1)
  have hφc : φ.spin c = decide (cubeCoord c 1 < ref v) := by
    rw [← he]
    exact hφ v (cubeCoord c 1)
  have htop : top v ≠ ref v := by
    intro heq
    apply hchange
    rw [hHc, hφc, heq]
  obtain ⟨d, hd, hdall, hadded⟩ := h.outerPatch_innerColumn_creator v htop
  have hac : axisPlanePoint 0 c ∈ axisDefectSupport 0 a.1.1.1 φ.spin :=
    axisDefectSupport_of_spin_ne 0 _ _ c ha
  have hdc : axisPlanePoint 0 c ∈ axisDefectSupport 0 d.1.1 φ.spin := by
    have hneq : h.intermediate.1 (axisColumnCube 1 v (cubeCoord c 1)) ≠
        φ.spin (axisColumnCube 1 v (cubeCoord c 1)) := by simpa [he] using hchange
    have hs := hdall (cubeCoord c 1) hneq
    simpa [he] using hs
  have hEq : d = a.1 := by
    by_contra hne
    exact h.outerSeparated d hd a.1 a.2 hne (axisPlanePoint 0 c) hdc
      (axisPlanePoint 0 c) hac (Or.inl rfl)
  subst d
  let q := axisColumnDot 1 v (charge (axisDefectSupport.axisFiber 1 h.intermediate.1 v))
  have hdot := axisColumnDot_mem 1 h.intermediate.1 top hH
    (nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1)) v hc
  have hqInner : q ∈ h.innerFootprint g := by
    change q ∈ axisReferenceFootprint 1 h.intermediate.1
      (nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1))
    simpa [q] using hdot
  have hsup : (axisDefectSupport 0 a.1.1.1 φ.spin).Nonempty := a.1.2.2.2.1
  obtain ⟨r, hr⟩ := axisReferenceFootprint_nonempty 0 φ.spin
    (planarHistory_reference_orders φ).1 (φ.ends 0)
    (axisDefectSupport 0 a.1.1.1 φ.spin) hsup
  have hcarrier : r ∈ h.faceCarrier q := by
    unfold faceCarrier sosLocalityFaceCarrier
    right
    exact ⟨a.1, a.2, hadded, hr⟩
  have hrg : r ∈ h.carriedFootprint g :=
    Set.mem_iUnion₂.mpr ⟨q, hqInner, hcarrier⟩
  have hadj : h.overlapGraph.Adj (Sum.inl a) (Sum.inr g) := by
    constructor
    · simp
    · exact ⟨r, hr, hrg⟩
  exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj

/-- Base defects retained by one enlarged planar component. -/
def selectedByEnlargedComponent (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) (d : h.Defect) : Prop :=
  h.overlapGraph.connectedComponentMk d ∈ A.supp

/-- The outer family retained by an enlarged planar component. -/
def selectedOuterSubfamily (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    Finset (SosFinitePlanarDefect 0 φ.spin) := by
  classical
  exact h.outerDefects.filter (fun d => ∃ hd : d ∈ h.outerDefects,
    h.selectedByEnlargedComponent β A (Sum.inl ⟨d, hd⟩))

/-- Outer separation is inherited by component deletion. -/
theorem selectedOuterSubfamily_separated (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    SosFinitePlanarSeparated (h.selectedOuterSubfamily β A) := by
  intro d hd e he hne x hx y hy
  exact h.outerSeparated d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp he).1 hne x hx y hy

/-- The intermediate obtained by retaining exactly the outer defects of the
base components in one enlarged planar component. -/
def selectedIntermediate (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) : SosFinitePlanarState φ.spin :=
  ⟨sosPlanarPatchFamily 0 φ.spin (h.selectedOuterSubfamily β A),
    sosPlanarPatchFamily_finite (h.selectedOuterSubfamily β A)⟩

theorem selectedIntermediate_tetris (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    tetris 0 (h.selectedIntermediate β A).1 = φ.spin := by
  apply sosPlanarPatchFamily_tetris (h.selectedOuterSubfamily β A)
    (h.selectedOuterSubfamily_separated β A)
  · exact tetris_eq_self_of_antitone 0 φ.spin (φ.ends 0)
      (planarHistory_reference_orders φ).1
  · intro d hd
    exact d.2.1

theorem selectedIntermediate_antitoneOne (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    AntitoneIn 1 (h.selectedIntermediate β A).1 := by
  apply sosPlanarPatchFamily_antitone (h.selectedOuterSubfamily β A)
    (h.selectedOuterSubfamily_separated β A) (planarHistory_reference_orders φ).2.1
  intro d hd
  exact h.outerDefect_antitoneOne ⟨d, (Finset.mem_filter.mp hd).1⟩

theorem selectedIntermediate_antitoneTwo (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    AntitoneIn 2 (h.selectedIntermediate β A).1 := by
  apply sosPlanarPatchFamily_antitone (h.selectedOuterSubfamily β A)
    (h.selectedOuterSubfamily_separated β A) (planarHistory_reference_orders φ).2.2
  intro d hd
  exact d.2.2.1

/-- On the full two-square neighborhood of every retained inner member,
deleting other outer components leaves the intermediate unchanged. -/
theorem selectedIntermediate_eq_on_innerNeighborhood
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) (g : h.InnerDefect)
    (hg : h.selectedByEnlargedComponent β A (Sum.inr g)) :
    ∀ c, axisPlanePoint 1 c ∈ nbhd2
      (axisDefectSupport 1 g.1.1.1 h.intermediate.1) →
      (h.selectedIntermediate β A).1 c = h.intermediate.1 c := by
  intro c hc
  by_cases hselected : ∃ d ∈ h.selectedOuterSubfamily β A,
      axisPlanePoint 0 c ∈ axisDefectSupport 0 d.1.1 φ.spin
  · obtain ⟨d, hd, hds⟩ := hselected
    have hfull : d ∈ h.outerDefects := (Finset.mem_filter.mp hd).1
    have h₀ := sosPlanarPatchFamily_eq_on_member (h.selectedOuterSubfamily β A)
      (h.selectedOuterSubfamily_separated β A) d hd c hds
    have h₁ := h.outerPatch.1 d hfull c hds
    exact h₀.trans h₁.symm
  · have hH : h.intermediate.1 c = φ.spin c := by
      by_contra hchange
      have hs : axisPlanePoint 0 c ∈ axisDefectSupport 0 h.intermediate.1 φ.spin := by
        rw [axisDefectSupport_eq_changedCube_image]
        exact ⟨c, hchange, rfl⟩
      obtain ⟨d, hd, hds⟩ := (planarHistory_patch_support_iff 0 φ.spin
        h.intermediate.1 h.outerDefects h.outerPatch (axisPlanePoint 0 c)).mp hs
      have hpatch := h.outerPatch.1 d hd c hds
      have houterChange : d.1.1 c ≠ φ.spin c := by
        intro heq
        exact hchange (hpatch.trans heq)
      let od : h.OuterDefect := ⟨d, hd⟩
      have hsame := h.outerDefect_innerNeighborhood_same_component
        g od c hc houterChange
      have hkeep : h.selectedByEnlargedComponent β A (Sum.inl od) := by
        change h.overlapGraph.connectedComponentMk (Sum.inl od) ∈ A.supp
        change h.overlapGraph.connectedComponentMk (Sum.inr g) ∈ A.supp at hg
        rw [hsame]
        exact hg
      exact hselected ⟨d, Finset.mem_filter.mpr ⟨hd, ⟨hd, hkeep⟩⟩, hds⟩
    have hselectedPatch := sosPlanarPatchFamily_eq_off_support
      (h.selectedOuterSubfamily β A) c (by
        intro d hd hds
        exact hselected ⟨d, hd, hds⟩)
    exact hselectedPatch.trans hH.symm

/-- The original inner family retained by the base components of one
enlarged planar component. -/
def selectedInnerSubfamily (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    Finset (SosFinitePlanarDefect 1 h.intermediate.1) := by
  classical
  exact h.innerDefects.filter (fun g => ∃ hg : g ∈ h.innerDefects,
    h.selectedByEnlargedComponent β A (Sum.inr ⟨g, hg⟩))
/-- Inner separation is inherited by the selected subfamily. -/
theorem selectedInnerSubfamily_separated (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    SosFinitePlanarSeparated (h.selectedInnerSubfamily β A) := by
  intro d hd e he hne x hx y hy
  exact h.innerSeparated d (Finset.mem_filter.mp hd).1 e
    (Finset.mem_filter.mp he).1 hne x hx y hy
/-- The inner members are transported to the selected intermediate by the
actual whole-fiber rebase. The neighborhood agreement is the deletion lemma
above, so every rebased support and connectedness witness remains actual. -/
def selectedInnerRebasedSubfamily (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    Finset (SosFinitePlanarDefect 1 (h.selectedIntermediate β A).1) := by
  let ρ := (h.selectedIntermediate β A).1
  have hρ : tetris 1 ρ = ρ := tetris_eq_self_of_antitone 1 ρ
    (planarHistory_state_ends (h.selectedIntermediate β A) 1 (φ.ends 1))
    (h.selectedIntermediate_antitoneOne β A)
  exact planarHistory_rebaseFamily_of_localAgreement 1 h.intermediate.1 ρ
    (h.selectedInnerSubfamily β A) hρ
    (h.selectedIntermediate_antitoneTwo β A) (by
      intro g hg c hc
      obtain ⟨hg0, hgkeep⟩ := (Finset.mem_filter.mp hg).2
      exact (h.selectedIntermediate_eq_on_innerNeighborhood β A
        ⟨g, hg0⟩ hgkeep c hc).symm)
/-- Actual one-to-one indexing of selected original inner defects by the
rebased inner defects stored in the deletion history. -/
noncomputable def selectedInnerRebaseEquiv (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    ↥(h.selectedInnerSubfamily β A) ≃ ↥(h.selectedInnerRebasedSubfamily β A) := by
  let mid := h.selectedIntermediate β A
  let ρ := mid.1
  have hρ : tetris 1 ρ = ρ := tetris_eq_self_of_antitone 1 ρ
    (planarHistory_state_ends mid 1 (φ.ends 1)) (h.selectedIntermediate_antitoneOne β A)
  exact planarHistory_rebaseFamilyEquiv 1 h.intermediate.1 ρ
    (h.selectedInnerSubfamily β A) hρ (h.selectedIntermediate_antitoneTwo β A)
    (by
      intro g hg c hc
      obtain ⟨hg0, hkeep⟩ := (Finset.mem_filter.mp hg).2
      exact (h.selectedIntermediate_eq_on_innerNeighborhood β A
        ⟨g, hg0⟩ hkeep c hc).symm)
/-- The selected rebase equivalence preserves each actual transverse support. -/
theorem selectedInnerRebaseEquiv_support (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (g : ↥(h.selectedInnerSubfamily β A)) :
    axisDefectSupport 1 (h.selectedInnerRebaseEquiv β A g).1.1.1
        (h.selectedIntermediate β A).1 = axisDefectSupport 1 g.1.1.1 h.intermediate.1 := by
  let mid := h.selectedIntermediate β A
  let ρ := mid.1
  have hρ : tetris 1 ρ = ρ := tetris_eq_self_of_antitone 1 ρ
    (planarHistory_state_ends mid 1 (φ.ends 1)) (h.selectedIntermediate_antitoneOne β A)
  have hl : ∀ d ∈ h.selectedInnerSubfamily β A, ∀ c,
      axisPlanePoint 1 c ∈ nbhd2 (axisDefectSupport 1 d.1.1 h.intermediate.1) →
        h.intermediate.1 c = ρ c := by
    intro d hd c hc
    obtain ⟨hd0, hkeep⟩ := (Finset.mem_filter.mp hd).2
    exact (h.selectedIntermediate_eq_on_innerNeighborhood β A
      ⟨d, hd0⟩ hkeep c hc).symm
  exact planarHistory_rebaseFamilyEquiv_support 1 h.intermediate.1 ρ
    (h.selectedInnerSubfamily β A) hρ (h.selectedIntermediate_antitoneTwo β A) hl g
/-- Faces added by an actual finite planar outer defect. -/
def planarHistoryAddedFaces (h : SosFinitePlanarHistory φ) (a : h.OuterDefect) :
    Set OrientedReferenceFace :=
  orientedReferenceFaces a.1.1 \ orientedReferenceFaces φ.spin
/-- Component deletion produces an actual finite planar two-step history.
Its outer family is restricted to exactly the base components in `A`, and
its inner family is the corresponding reference-rebased restriction. -/
def selectedPlanarHistory (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) : SosFinitePlanarHistory φ := by
  let mid := h.selectedIntermediate β A
  let inner := h.selectedInnerRebasedSubfamily β A
  let final := sosPlanarPatchFamily 1 mid.1 inner
  have hOuterSep := h.selectedOuterSubfamily_separated β A
  have hInnerSep : SosFinitePlanarSeparated inner := by
    have hρ : tetris 1 mid.1 = mid.1 := tetris_eq_self_of_antitone 1 mid.1
      (planarHistory_state_ends mid 1 (φ.ends 1)) (h.selectedIntermediate_antitoneOne β A)
    exact planarHistory_rebaseFamily_separated 1 h.intermediate.1 mid.1
      (h.selectedInnerSubfamily β A) hρ (h.selectedIntermediate_antitoneTwo β A)
      (by
        intro g hg c hc
        obtain ⟨hg0, hgkeep⟩ := (Finset.mem_filter.mp hg).2
        exact (h.selectedIntermediate_eq_on_innerNeighborhood β A
          ⟨g, hg0⟩ hgkeep c hc).symm)
      (h.selectedInnerSubfamily_separated β A)
  have hmid0 : tetris 0 mid.1 = φ.spin := h.selectedIntermediate_tetris β A
  have hmid1 : tetris 1 mid.1 = mid.1 := tetris_eq_self_of_antitone 1 mid.1
    (planarHistory_state_ends mid 1 (φ.ends 1)) (h.selectedIntermediate_antitoneOne β A)
  have hfinal1 : tetris 1 final = mid.1 := by
    exact sosPlanarPatchFamily_tetris inner hInnerSep hmid1 (by
      intro d hd
      exact d.2.1)
  have hfinalAnti : AntitoneIn 2 final := by
    exact sosPlanarPatchFamily_antitone inner hInnerSep
      (h.selectedIntermediate_antitoneTwo β A) (by
        intro d hd
        exact d.2.2.1)
  have hfinalFinite : {c | final c ≠ φ.spin c}.Finite := by
    have hU := mid.2.union (sosPlanarPatchFamily_finite inner)
    apply hU.subset
    intro c hc
    by_contra hn
    have hmid : mid.1 c = φ.spin c := by
      by_contra hne
      exact hn (Or.inl hne)
    have hstep : final c = mid.1 c := by
      by_contra hne
      exact hn (Or.inr hne)
    exact hc (hstep.trans hmid)
  exact {
    intermediate := mid
    finalState := ⟨final, hfinalFinite⟩
    spinConstraints := ⟨hmid0, hfinal1, h.selectedIntermediate_antitoneOne β A,
      h.selectedIntermediate_antitoneTwo β A, hfinalAnti⟩
    outerDefects := h.selectedOuterSubfamily β A
    outerSeparated := hOuterSep
    outerPatch := sosPlanarPatchFamily_realizes _ hOuterSep
    innerDefects := inner
    innerSeparated := hInnerSep
    innerPatch := sosPlanarPatchFamily_realizes _ hInnerSep
  }
/-- The inner reference footprint is unchanged by deletion on a retained
component.  The rebased defect has the same support, and the intermediate
agrees on both endpoints of every face in its two-square neighborhood. -/
theorem selectedInnerFootprint_eq (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) (g : h.InnerDefect)
    (hg : h.selectedByEnlargedComponent β A (Sum.inr g)) :
    (h.selectedPlanarHistory β A).innerFootprint
        (h.selectedInnerRebaseEquiv β A ⟨g, Finset.mem_filter.mpr
          ⟨g.2, ⟨g.2, hg⟩⟩⟩) = h.innerFootprint g := by
  let g' : ↥(h.selectedInnerSubfamily β A) :=
    ⟨g, Finset.mem_filter.mpr ⟨g.2, ⟨g.2, hg⟩⟩⟩
  change axisReferenceFootprint 1 (h.selectedIntermediate β A).1
      (nbhd2 (axisDefectSupport 1 (h.selectedInnerRebaseEquiv β A g').1.1.1
        (h.selectedIntermediate β A).1)) =
    axisReferenceFootprint 1 h.intermediate.1
      (nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1))
  rw [h.selectedInnerRebaseEquiv_support β A g']
  have hloc := h.selectedIntermediate_eq_on_innerNeighborhood β A g hg
  ext q
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  constructor
  · rintro ⟨hq, hq₁, hq₂⟩
    have hface : q ∈ orientedReferenceFaces (h.selectedIntermediate β A).1 ↔
        q ∈ orientedReferenceFaces h.intermediate.1 := by
      simp only [orientedReferenceFaces, Set.mem_setOf_eq, IsReferencePlaquette,
        hloc q.1.1 hq₁, hloc (q.1.1 + TiltedIsing.unitVec q.1.2) hq₂]
    exact ⟨hface.mp hq, hq₁, hq₂⟩
  · rintro ⟨hq, hq₁, hq₂⟩
    have hface : q ∈ orientedReferenceFaces (h.selectedIntermediate β A).1 ↔
        q ∈ orientedReferenceFaces h.intermediate.1 := by
      simp only [orientedReferenceFaces, Set.mem_setOf_eq, IsReferencePlaquette,
        hloc q.1.1 hq₁, hloc (q.1.1 + TiltedIsing.unitVec q.1.2) hq₂]
    exact ⟨hface.mpr hq, hq₁, hq₂⟩
/-- Every outer defect creating a face in a retained inner footprint belongs
to the same base component and is therefore retained by deletion. -/
theorem selectedOuterCreator_mem (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) (g : h.InnerDefect)
    (hg : h.selectedByEnlargedComponent β A (Sum.inr g))
    (q : OrientedReferenceFace) (hq : q ∈ h.innerFootprint g)
    (a : h.OuterDefect) (ha : q ∈ h.planarHistoryAddedFaces a) :
    a.1 ∈ h.selectedOuterSubfamily β A := by
  have hsup : (axisDefectSupport 0 a.1.1 φ.spin).Nonempty := a.1.2.2.2.1
  obtain ⟨r, hr⟩ := axisReferenceFootprint_nonempty 0 φ.spin
    (planarHistory_reference_orders φ).1 (φ.ends 0)
    (axisDefectSupport 0 a.1.1 φ.spin) hsup
  have hcarrier : r ∈ h.faceCarrier q := by
    change r ∈
      ({r | r = q ∧ q ∈ orientedReferenceFaces h.intermediate.1 ∩
          orientedReferenceFaces φ.spin} ∪
        {r | ∃ d ∈ h.outerDefects,
          q ∈ orientedReferenceFaces d.1.1 \ orientedReferenceFaces φ.spin ∧
            r ∈ axisReferenceFootprint 0 φ.spin
              (nbhd2 (axisDefectSupport 0 d.1.1 φ.spin))})
    change _ ∨ _
    right
    refine ⟨a.1, a.2, ?_, hr⟩
    simpa [planarHistoryAddedFaces] using ha
  have hrg : r ∈ h.carriedFootprint g :=
    Set.mem_iUnion₂.mpr ⟨q, hq, hcarrier⟩
  have hadj : h.overlapGraph.Adj (Sum.inl a) (Sum.inr g) :=
    ⟨by simp, ⟨r, hr, hrg⟩⟩
  have hsame := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
  apply Finset.mem_filter.mpr
  refine ⟨a.2, ⟨a.2, ?_⟩⟩
  change h.overlapGraph.connectedComponentMk (Sum.inl a) ∈ A.supp
  rw [hsame]
  exact hg
/-- The full source face-carrier formula is preserved on every retained
inner footprint. This includes unchanged reference faces and every outer
creator in the actual history. -/
theorem selectedFaceCarrier_eq (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) (g : h.InnerDefect)
    (hg : h.selectedByEnlargedComponent β A (Sum.inr g))
    (q : OrientedReferenceFace) (hq : q ∈ h.innerFootprint g) :
    (h.selectedPlanarHistory β A).faceCarrier q = h.faceCarrier q := by
  have hloc := h.selectedIntermediate_eq_on_innerNeighborhood β A g hg
  have hface : q ∈ orientedReferenceFaces (h.selectedIntermediate β A).1 ↔
      q ∈ orientedReferenceFaces h.intermediate.1 := by
    simp only [orientedReferenceFaces, Set.mem_setOf_eq, IsReferencePlaquette,
      hloc q.1.1 hq.2.1, hloc (q.1.1 + TiltedIsing.unitVec q.1.2) hq.2.2]
  ext r
  unfold SosFinitePlanarHistory.faceCarrier sosLocalityFaceCarrier
  simp only [Set.mem_union, Set.mem_setOf_eq]
  change ((r = q ∧ q ∈ orientedReferenceFaces (h.selectedIntermediate β A).1 ∩
      orientedReferenceFaces φ.spin) ∨
      ∃ a, a ∈ (h.selectedPlanarHistory β A).outerDefects ∧
        q ∈ (orientedReferenceFaces a.1.1 \ orientedReferenceFaces φ.spin) ∧
        r ∈ axisReferenceFootprint 0 φ.spin
          (nbhd2 (axisDefectSupport 0 a.1.1 φ.spin))) ↔
    ((r = q ∧ q ∈ orientedReferenceFaces h.intermediate.1 ∩
      orientedReferenceFaces φ.spin) ∨
      ∃ a, a ∈ h.outerDefects ∧
        q ∈ (orientedReferenceFaces a.1.1 \ orientedReferenceFaces φ.spin) ∧
        r ∈ axisReferenceFootprint 0 φ.spin
          (nbhd2 (axisDefectSupport 0 a.1.1 φ.spin)))
  constructor
  · rintro (hr | ⟨a, ha, hnew, hfoot⟩)
    · exact Or.inl ⟨hr.1, hface.mp hr.2.1, hr.2.2⟩
    · exact Or.inr ⟨a, (Finset.mem_filter.mp ha).1, hnew, hfoot⟩
  · rintro (hr | ⟨a, ha, hnew, hfoot⟩)
    · exact Or.inl ⟨hr.1, hface.mpr hr.2.1, hr.2.2⟩
    · let a' : h.OuterDefect := ⟨a, ha⟩
      have hkeep := h.selectedOuterCreator_mem β A g hg q hq a' hnew
      exact Or.inr ⟨a, hkeep, hnew, hfoot⟩
/-- The complete carried footprint of each retained, rebased inner defect
is unchanged under deletion of all other base components. -/
theorem selectedCarriedFootprint_eq (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) (g : h.InnerDefect)
    (hg : h.selectedByEnlargedComponent β A (Sum.inr g)) :
    (h.selectedPlanarHistory β A).carriedFootprint
        (h.selectedInnerRebaseEquiv β A ⟨g, Finset.mem_filter.mpr
          ⟨g.2, ⟨g.2, hg⟩⟩⟩) = h.carriedFootprint g := by
  let g' : ↥(h.selectedInnerSubfamily β A) :=
    ⟨g, Finset.mem_filter.mpr ⟨g.2, ⟨g.2, hg⟩⟩⟩
  have hfp := h.selectedInnerFootprint_eq β A g hg
  change (h.selectedPlanarHistory β A).carriedFootprint
      (h.selectedInnerRebaseEquiv β A g') = h.carriedFootprint g
  unfold SosFinitePlanarHistory.carriedFootprint
  rw [hfp]
  apply Set.iUnion₂_congr
  intro q hq
  exact h.selectedFaceCarrier_eq β A g hg q hq
/-- Map every original defect in the selected enlarged component to its
actual member in the component-deleted finite history. Inner defects use
the support-preserving rebase equivalence. -/
noncomputable def selectedPlanarDefectMap (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    {d : h.Defect // h.selectedByEnlargedComponent β A d} →
      (h.selectedPlanarHistory β A).Defect
  | ⟨Sum.inl a, ha⟩ =>
      Sum.inl ⟨a.1, Finset.mem_filter.mpr ⟨a.2, ⟨a.2, ha⟩⟩⟩
  | ⟨Sum.inr g, hg⟩ =>
      Sum.inr (h.selectedInnerRebaseEquiv β A
        ⟨g.1, Finset.mem_filter.mpr ⟨g.2, ⟨g.2, hg⟩⟩⟩)
/-- The selected defect map is a bijection: deletion keeps exactly the
original base members in `A` and rebases exactly its inner members. -/
theorem selectedPlanarDefectMap_bijective (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    Function.Bijective (h.selectedPlanarDefectMap β A) := by
  constructor
  · intro x y hxy
    cases x with
    | mk x hx =>
      cases x with
      | inl a =>
        cases y with
        | mk y hy =>
          cases y with
          | inl b =>
            simp only [selectedPlanarDefectMap] at hxy
            apply Subtype.ext
            have he :
                (⟨a.1, Finset.mem_filter.mpr ⟨a.2, ⟨a.2, hx⟩⟩⟩ :
                  ↥(h.selectedOuterSubfamily β A)) =
                ⟨b.1, Finset.mem_filter.mpr ⟨b.2, ⟨b.2, hy⟩⟩⟩ :=
              Sum.inl.inj hxy
            have hraw : a.1 = b.1 :=
              congrArg (fun z : ↥(h.selectedOuterSubfamily β A) =>
                (z : SosFinitePlanarDefect 0 φ.spin)) he
            exact congrArg Sum.inl (Subtype.ext hraw)
          | inr b => cases hxy
      | inr a =>
        cases y with
        | mk y hy =>
          cases y with
          | inl b => cases hxy
          | inr b =>
            let e := h.selectedInnerRebaseEquiv β A
            let ga : ↥(h.selectedInnerSubfamily β A) :=
              ⟨a.1, Finset.mem_filter.mpr ⟨a.2, ⟨a.2, hx⟩⟩⟩
            let gb : ↥(h.selectedInnerSubfamily β A) :=
              ⟨b.1, Finset.mem_filter.mpr ⟨b.2, ⟨b.2, hy⟩⟩⟩
            simp only [selectedPlanarDefectMap] at hxy
            have he : e ga = e gb := Sum.inr.inj hxy
            apply Subtype.ext
            have hraw : a.1 = b.1 := by
              exact congrArg (fun z : ↥(h.selectedInnerSubfamily β A) =>
                (z : SosFinitePlanarDefect 1 h.intermediate.1)) (e.injective he)
            exact congrArg Sum.inr (Subtype.ext hraw)
  · intro y
    cases y with
    | inl a =>
      obtain ⟨ha, ⟨_, hkeep⟩⟩ := Finset.mem_filter.mp a.2
      refine ⟨⟨Sum.inl ⟨a.1, ha⟩, hkeep⟩, ?_⟩
      simp [selectedPlanarDefectMap]
    | inr b =>
      let e := h.selectedInnerRebaseEquiv β A
      let g := e.symm b
      obtain ⟨hg, ⟨_, hkeep⟩⟩ := Finset.mem_filter.mp g.2
      refine ⟨⟨Sum.inr ⟨g.1, hg⟩, hkeep⟩, ?_⟩
      simp only [selectedPlanarDefectMap]
      exact congrArg Sum.inr (e.apply_symm_apply b)
/-- The selected defect bijection, packaged as an equivalence for graph
and component transport. -/
noncomputable def selectedPlanarDefectEquiv (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    {d : h.Defect // h.selectedByEnlargedComponent β A d} ≃
      (h.selectedPlanarHistory β A).Defect :=
  Equiv.ofBijective (h.selectedPlanarDefectMap β A)
    (h.selectedPlanarDefectMap_bijective β A)
/-- The selected defect map preserves every complete physical assigned
footprint, including the creating-owner union for inner defects. -/
theorem selectedPlanarDefectMap_assignedFootprint_eq
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (d : {d : h.Defect // h.selectedByEnlargedComponent β A d}) :
    (h.selectedPlanarHistory β A).assignedFootprint
      (h.selectedPlanarDefectMap β A d) = h.assignedFootprint d.1 := by
  cases d with
  | mk d hd =>
    cases d with
    | inl a => rfl
    | inr g =>
      change (h.selectedPlanarHistory β A).carriedFootprint
          (h.selectedInnerRebaseEquiv β A
            ⟨g.1, Finset.mem_filter.mpr ⟨g.2, ⟨g.2, hd⟩⟩⟩) = h.carriedFootprint g
      exact h.selectedCarriedFootprint_eq β A g hd

theorem selectedPlanarDefectEquiv_assignedFootprint_eq
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (d : {d : h.Defect // h.selectedByEnlargedComponent β A d}) :
    (h.selectedPlanarHistory β A).assignedFootprint
        (h.selectedPlanarDefectEquiv β A d) = h.assignedFootprint d.1 := by
  change (h.selectedPlanarHistory β A).assignedFootprint
      (h.selectedPlanarDefectMap β A d) = h.assignedFootprint d.1
  exact h.selectedPlanarDefectMap_assignedFootprint_eq β A d
/-- Canonical equivalence between the induced original defect graph on the
retained base components and the selected history's defect graph. -/
noncomputable def selectedPlanarHistory_overlapGraphIso
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    (h.overlapGraph.induce {d | h.selectedByEnlargedComponent β A d}) ≃g
      (h.selectedPlanarHistory β A).overlapGraph where
  toEquiv := h.selectedPlanarDefectEquiv β A
  map_rel_iff' := by
    intro x y
    change (h.selectedPlanarDefectEquiv β A x ≠ h.selectedPlanarDefectEquiv β A y ∧
      ((h.selectedPlanarHistory β A).assignedFootprint
        (h.selectedPlanarDefectEquiv β A x) ∩
        (h.selectedPlanarHistory β A).assignedFootprint
          (h.selectedPlanarDefectEquiv β A y)).Nonempty) ↔
      (x.1 ≠ y.1 ∧ (h.assignedFootprint x.1 ∩ h.assignedFootprint y.1).Nonempty)
    constructor
    · rintro ⟨hne, hint⟩
      refine ⟨?_, ?_⟩
      · intro hv
        apply hne
        exact congrArg (h.selectedPlanarDefectEquiv β A) (Subtype.ext hv)
      rw [h.selectedPlanarDefectEquiv_assignedFootprint_eq β A x,
        h.selectedPlanarDefectEquiv_assignedFootprint_eq β A y] at hint
      exact hint
    · rintro ⟨hne, hint⟩
      refine ⟨?_, ?_⟩
      · intro heq
        apply hne
        exact congrArg Subtype.val ((h.selectedPlanarDefectEquiv β A).injective heq)
      rw [← h.selectedPlanarDefectEquiv_assignedFootprint_eq β A x,
        ← h.selectedPlanarDefectEquiv_assignedFootprint_eq β A y] at hint
      exact hint
/-- The inclusion from the retained induced defect graph into the original graph. -/
def selectedPlanarInducedGraphInclusion (h : SosFinitePlanarHistory φ)
    (keep : h.overlapGraph.ConnectedComponent → Prop) :
    h.overlapGraph.induce {d | keep (h.overlapGraph.connectedComponentMk d)} →g
      h.overlapGraph where
  toFun d := d.1
  map_rel' := by intro a b hab; exact hab
/-- A connected component of the retained induced graph lies in one old component. -/
noncomputable def selectedPlanarInducedComponentToOld
    (h : SosFinitePlanarHistory φ)
    (keep : h.overlapGraph.ConnectedComponent → Prop) :
    (h.overlapGraph.induce {d | keep (h.overlapGraph.connectedComponentMk d)}).ConnectedComponent →
      {C : h.overlapGraph.ConnectedComponent // keep C} := by
  let G := h.overlapGraph
  let GI := G.induce {d | keep (G.connectedComponentMk d)}
  let inc := h.selectedPlanarInducedGraphInclusion keep
  intro C
  let a := Classical.choose C.exists_rep
  have ha : a ∈ C.supp := Classical.choose_spec C.exists_rep
  have hrep := (SimpleGraph.ConnectedComponent.mem_supp_iff C a).mp ha
  refine ⟨C.map inc, ?_⟩
  have hm : C.map inc = G.connectedComponentMk a.1 := by
    calc
      C.map inc = (GI.connectedComponentMk a).map inc := congrArg (fun D => D.map inc) hrep.symm
      _ = G.connectedComponentMk (inc a) := SimpleGraph.ConnectedComponent.map_mk inc a
      _ = G.connectedComponentMk a.1 := rfl
  rw [hm]
  exact a.2
/-- The inclusion-induced component map is injective because selection is constant on
each original connected component. -/
theorem selectedPlanarInducedComponentToOld_injective
    (h : SosFinitePlanarHistory φ)
    (keep : h.overlapGraph.ConnectedComponent → Prop) :
    Function.Injective (h.selectedPlanarInducedComponentToOld keep) := by
  let G := h.overlapGraph
  let S : Set h.Defect := {d | keep (G.connectedComponentMk d)}
  let GI := G.induce S
  let inc := h.selectedPlanarInducedGraphInclusion keep
  intro A B hab
  obtain ⟨a, ha⟩ := A.exists_rep
  obtain ⟨b, hb⟩ := B.exists_rep
  have hA : GI.connectedComponentMk a = A :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff A a).mp ha
  have hB : GI.connectedComponentMk b = B :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff B b).mp hb
  have hmA : A.map inc = G.connectedComponentMk a.1 := by
    calc
      A.map inc = (GI.connectedComponentMk a).map inc := congrArg (fun D => D.map inc) hA.symm
      _ = G.connectedComponentMk (inc a) := SimpleGraph.ConnectedComponent.map_mk inc a
      _ = G.connectedComponentMk a.1 := rfl
  have hmB : B.map inc = G.connectedComponentMk b.1 := by
    calc
      B.map inc = (GI.connectedComponentMk b).map inc := congrArg (fun D => D.map inc) hB.symm
      _ = G.connectedComponentMk (inc b) := SimpleGraph.ConnectedComponent.map_mk inc b
      _ = G.connectedComponentMk b.1 := rfl
  have habOld : G.connectedComponentMk a.1 = G.connectedComponentMk b.1 :=
    hmA.symm.trans ((congrArg Subtype.val hab).trans hmB)
  let C := G.connectedComponentMk a.1
  have hkeep : keep C := by
    change keep (G.connectedComponentMk a.1)
    rw [← hmA]
    exact (h.selectedPlanarInducedComponentToOld keep A).property
  have haC : a.1 ∈ C.supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr rfl
  have hbC : b.1 ∈ C.supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C b.1).mpr habOld.symm
  let lift : C.toSimpleGraph →g GI := {
    toFun := fun x => ⟨x.1, by
      have hx : G.connectedComponentMk x.1 = C :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff C x.1).mp x.2
      change keep (G.connectedComponentMk x.1)
      rw [hx]
      exact hkeep⟩
    map_rel' := by intro x y hxy; exact hxy }
  have hpath := C.connected_toSimpleGraph.preconnected ⟨a.1, haC⟩ ⟨b.1, hbC⟩
  obtain ⟨p⟩ := hpath
  have hreach0 : GI.Reachable (lift ⟨a.1, haC⟩) (lift ⟨b.1, hbC⟩) :=
    (p.map lift).reachable
  have hreach : GI.Reachable a b := by
    have hea : lift ⟨a.1, haC⟩ = a := by apply Subtype.ext; rfl
    have heb : lift ⟨b.1, hbC⟩ = b := by apply Subtype.ext; rfl
    rw [← hea, ← heb]
    exact hreach0
  calc
    A = GI.connectedComponentMk a := hA.symm
    _ = GI.connectedComponentMk b := SimpleGraph.ConnectedComponent.sound hreach
    _ = B := hB
/-- Every retained original component occurs in the induced graph. -/
theorem selectedPlanarInducedComponentToOld_surjective
    (h : SosFinitePlanarHistory φ)
    (keep : h.overlapGraph.ConnectedComponent → Prop) :
    Function.Surjective (h.selectedPlanarInducedComponentToOld keep) := by
  let G := h.overlapGraph
  let S : Set h.Defect := {d | keep (G.connectedComponentMk d)}
  let GI := G.induce S
  let inc := h.selectedPlanarInducedGraphInclusion keep
  intro C
  obtain ⟨d, hd⟩ := C.1.exists_rep
  have hdc : G.connectedComponentMk d = C.1 :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C.1 d).mp hd
  have hds : d ∈ S := by simpa [S, hdc] using C.2
  let a : {d : h.Defect // d ∈ S} := ⟨d, hds⟩
  refine ⟨GI.connectedComponentMk a, ?_⟩
  apply Subtype.ext
  change (GI.connectedComponentMk a).map inc = C.1
  rw [SimpleGraph.ConnectedComponent.map_mk]
  exact hdc
/-- Retained original base components correspond bijectively to the deleted history's
base components. -/
noncomputable def selectedPlanarHistory_componentEquiv
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    {C : h.overlapGraph.ConnectedComponent // C ∈ A.supp} ≃
      (h.selectedPlanarHistory β A).overlapGraph.ConnectedComponent := by
  let keep : h.overlapGraph.ConnectedComponent → Prop := fun C => C ∈ A.supp
  let G := h.overlapGraph
  let GI := G.induce {d | keep (G.connectedComponentMk d)}
  let oldEquiv := Equiv.ofBijective (h.selectedPlanarInducedComponentToOld keep)
    ⟨h.selectedPlanarInducedComponentToOld_injective keep,
      h.selectedPlanarInducedComponentToOld_surjective keep⟩
  let vertexEquiv :
      {d : h.Defect // keep (G.connectedComponentMk d)} ≃
        {d : h.Defect // h.selectedByEnlargedComponent β A d} := {
    toFun := fun x => ⟨x.1, by
      simpa [selectedByEnlargedComponent, keep, G] using x.2⟩
    invFun := fun x => ⟨x.1, by
      simpa [selectedByEnlargedComponent, keep, G] using x.2⟩
    left_inv := by intro x; apply Subtype.ext; rfl
    right_inv := by intro x; apply Subtype.ext; rfl
  }
  let vertexIso : GI ≃g
      (h.overlapGraph.induce {d | h.selectedByEnlargedComponent β A d}) := {
    toEquiv := vertexEquiv
    map_rel_iff' := by intro x y; rfl
  }
  exact oldEquiv.symm.trans
    ((vertexIso.connectedComponentEquiv).trans
      (h.selectedPlanarHistory_overlapGraphIso β A).connectedComponentEquiv)
/-- A retained defect belongs to the deleted component exactly when its original defect
belongs to the corresponding old component. -/
theorem selectedPlanarHistory_componentEquiv_mem
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (C : {C : h.overlapGraph.ConnectedComponent // C ∈ A.supp})
    (d : {d : h.Defect // h.selectedByEnlargedComponent β A d}) :
    h.selectedPlanarDefectEquiv β A d ∈
        (h.selectedPlanarHistory_componentEquiv β A C).supp ↔ d.1 ∈ C.1.supp := by
  let keep : h.overlapGraph.ConnectedComponent → Prop := fun D => D ∈ A.supp
  let G := h.overlapGraph
  let GI := G.induce {d | keep (G.connectedComponentMk d)}
  let oldEquiv := Equiv.ofBijective (h.selectedPlanarInducedComponentToOld keep)
    ⟨h.selectedPlanarInducedComponentToOld_injective keep,
      h.selectedPlanarInducedComponentToOld_surjective keep⟩
  let cI := oldEquiv.symm C
  let vertexEquiv :
      {d : h.Defect // keep (G.connectedComponentMk d)} ≃
        {d : h.Defect // h.selectedByEnlargedComponent β A d} := {
    toFun := fun x => ⟨x.1, by
      simpa [selectedByEnlargedComponent, keep, G] using x.2⟩
    invFun := fun x => ⟨x.1, by
      simpa [selectedByEnlargedComponent, keep, G] using x.2⟩
    left_inv := by intro x; apply Subtype.ext; rfl
    right_inv := by intro x; apply Subtype.ext; rfl
  }
  let vertexIso : GI ≃g
      (h.overlapGraph.induce {d | h.selectedByEnlargedComponent β A d}) := {
    toEquiv := vertexEquiv
    map_rel_iff' := by intro x y; rfl
  }
  let cSelected := vertexIso.connectedComponentEquiv cI
  let historyIso := h.selectedPlanarHistory_overlapGraphIso β A
  let isoComponent := historyIso.connectedComponentEquiv cSelected
  have hIsoHistory : h.selectedPlanarDefectEquiv β A d ∈
      isoComponent.supp ↔ d ∈ cSelected.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
      (φ := historyIso) (C := cSelected)
  change h.selectedPlanarDefectEquiv β A d ∈
      isoComponent.supp ↔ d.1 ∈ C.1.supp
  rw [hIsoHistory]
  have hIsoVertex : d ∈ cSelected.supp ↔ vertexEquiv.symm d ∈ cI.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
      (φ := vertexIso) (C := cI)
  rw [hIsoVertex]
  change (GI.connectedComponentMk (vertexEquiv.symm d) = cI) ↔ d.1 ∈ C.1.supp
  have hmapC : cI.map (h.selectedPlanarInducedGraphInclusion keep) = C.1 := by
    have hEq := congrArg Subtype.val (oldEquiv.apply_symm_apply C)
    change cI.map (h.selectedPlanarInducedGraphInclusion keep) = C.1 at hEq
    exact hEq
  constructor
  · intro hcc
    have hOld : G.connectedComponentMk d.1 = C.1 := by
      calc
        G.connectedComponentMk d.1 = (GI.connectedComponentMk (vertexEquiv.symm d)).map
            (h.selectedPlanarInducedGraphInclusion keep) := by
              rw [SimpleGraph.ConnectedComponent.map_mk]
              rfl
        _ = cI.map (h.selectedPlanarInducedGraphInclusion keep) :=
          congrArg (fun D => D.map (h.selectedPlanarInducedGraphInclusion keep)) hcc
        _ = C.1 := hmapC
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff C.1 d.1).mpr hOld
  · intro hd
    apply oldEquiv.injective
    have hC : G.connectedComponentMk d.1 = C.1 :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C.1 d.1).mp hd
    have hm : oldEquiv (GI.connectedComponentMk (vertexEquiv.symm d)) = C := by
      apply Subtype.ext
      change (GI.connectedComponentMk (vertexEquiv.symm d)).map
        (h.selectedPlanarInducedGraphInclusion keep) = C.1
      rw [SimpleGraph.ConnectedComponent.map_mk]
      exact hC
    exact hm.trans (oldEquiv.apply_symm_apply C).symm
/-- Every original outer member changing a retained planar column is in the
component deletion constructor. -/
def planarEnlargedComponentPattern (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) : Set (HexVertex × HexVertex) :=
  ⋃ C ∈ A.supp, h.selectedPattern β C

theorem selectedOuter_contains_column_changes (h : SosFinitePlanarHistory φ)
    (β : ℝ) (A : (h.enlargedGraph β).ConnectedComponent) (z : Square)
    (hR : 2 ≤ historyRadius β)
    (hface : SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈
      h.planarEnlargedComponentPattern β A) :
    ∀ d : h.OuterDefect, (∃ k : ℤ,
      d.1.1.1 (z.1, z.2, k) ≠ φ.spin (z.1, z.2, k)) →
      h.selectedByEnlargedComponent β A (Sum.inl d) := by
  intro d hd
  obtain ⟨C, ⟨hfaceC, hchanges⟩, hunique⟩ := h.columnComponent z (Or.inl (by
    obtain ⟨k, hk⟩ := hd
    have hsup : axisPlanePoint 0 (z.1,z.2,k) ∈ axisDefectSupport 0 d.1.1.1 φ.spin :=
      axisDefectSupport_of_spin_ne 0 _ _ _ hk
    have hmid : h.intermediate.1 (z.1,z.2,k) ≠ φ.spin (z.1,z.2,k) := by
      have hp := h.outerPatch.1 d.1 d.2 (z.1,z.2,k) hsup
      intro heq
      exact hk (hp.symm.trans heq)
    exact (sosPhysicalDisplacement_ne_zero_iff _ _
      (sosColumnCarrier_verticalGraph h.intermediate.1
        (planarHistory_state_ends h.intermediate 2 (φ.ends 2))
        h.spinConstraints.2.2.2.1)
      (sosColumnCarrier_verticalGraph φ.spin (φ.ends 2)
        (planarHistory_reference_orders φ).2.2) z).2 ⟨k, hmid⟩))
  have hdC : Sum.inl d ∈ C.supp := hchanges (Sum.inl d) hd
  have htileC : SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈
      h.selectedPattern β C := by
    have hcomponent : columnReferenceFace φ.spin z ∈ h.componentFootprint C := hfaceC
    have htile : SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈
        h.componentTiles C := by
      rw [SosFinitePlanarHistory.componentTiles]
      apply Finset.mem_image.mpr
      exact ⟨columnReferenceFace φ.spin z,
        (h.componentFootprint_finite C).mem_toFinset.mpr hcomponent, rfl⟩
    exact h.componentTiles_subset_selectedPattern β hR C htile
  obtain ⟨D, hDA, htileD⟩ := Set.mem_iUnion₂.mp hface
  have hCD : C = D ∨ (h.enlargedGraph β).Adj C D := by
    by_cases heq : C = D
    · exact Or.inl heq
    · exact Or.inr ⟨heq, SosFinitePlanarHistory.faceTile
        (columnReferenceFace φ.spin z), htileC, htileD⟩
  have hCA : C ∈ A.supp := by
    rcases hCD with heq | hadj
    · rw [heq]
      exact hDA
    · exact A.mem_supp_of_adj_mem_supp hDA hadj.symm
  have hCm : h.overlapGraph.connectedComponentMk (Sum.inl d) = C :=
    (C.mem_supp_iff (Sum.inl d)).mp hdC
  change h.overlapGraph.connectedComponentMk (Sum.inl d) ∈ A.supp
  rw [hCm]
  exact hCA
/-- Every original inner member changing a retained planar column belongs to
the same enlarged component. -/
theorem selectedInner_contains_column_changes (h : SosFinitePlanarHistory φ)
    (β : ℝ) (A : (h.enlargedGraph β).ConnectedComponent) (z : Square)
    (hR : 2 ≤ historyRadius β)
    (hface : SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈
      h.planarEnlargedComponentPattern β A) :
    ∀ d : h.InnerDefect, (∃ k : ℤ,
      d.1.1.1 (z.1, z.2, k) ≠ h.intermediate.1 (z.1, z.2, k)) →
      h.selectedByEnlargedComponent β A (Sum.inr d) := by
  intro d hd
  obtain ⟨C, ⟨hfaceC, hchanges⟩, hunique⟩ := h.columnComponent z (Or.inr (by
    obtain ⟨k, hk⟩ := hd
    have hsup : axisPlanePoint 1 (z.1,z.2,k) ∈
        axisDefectSupport 1 d.1.1.1 h.intermediate.1 :=
      axisDefectSupport_of_spin_ne 1 _ _ _ hk
    have hfinal : h.finalState.1 (z.1,z.2,k) ≠ h.intermediate.1 (z.1,z.2,k) := by
      have hp := h.innerPatch.1 d.1 d.2 (z.1,z.2,k) hsup
      intro heq
      exact hk (hp.symm.trans heq)
    exact (sosPhysicalDisplacement_ne_zero_iff _ _
      (sosColumnCarrier_verticalGraph h.finalState.1
        (planarHistory_state_ends h.finalState 2 (φ.ends 2))
        h.spinConstraints.2.2.2.2)
      (sosColumnCarrier_verticalGraph h.intermediate.1
        (planarHistory_state_ends h.intermediate 2 (φ.ends 2))
        h.spinConstraints.2.2.2.1) z).2 ⟨k, hfinal⟩))
  have hdC : Sum.inr d ∈ C.supp := hchanges (Sum.inr d) hd
  have htileC : SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈
      h.selectedPattern β C := by
    have htile : SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈
        h.componentTiles C := by
      rw [SosFinitePlanarHistory.componentTiles]
      apply Finset.mem_image.mpr
      exact ⟨columnReferenceFace φ.spin z,
        (h.componentFootprint_finite C).mem_toFinset.mpr hfaceC, rfl⟩
    exact h.componentTiles_subset_selectedPattern β hR C htile
  obtain ⟨D, hDA, htileD⟩ := Set.mem_iUnion₂.mp hface
  have hCD : C = D ∨ (h.enlargedGraph β).Adj C D := by
    by_cases heq : C = D
    · exact Or.inl heq
    · exact Or.inr ⟨heq, SosFinitePlanarHistory.faceTile
        (columnReferenceFace φ.spin z), htileC, htileD⟩
  have hCA : C ∈ A.supp := by
    rcases hCD with heq | hadj
    · rw [heq]
      exact hDA
    · exact A.mem_supp_of_adj_mem_supp hDA hadj.symm
  have hCm : h.overlapGraph.connectedComponentMk (Sum.inr d) = C :=
    (C.mem_supp_iff (Sum.inr d)).mp hdC
  change h.overlapGraph.connectedComponentMk (Sum.inr d) ∈ A.supp
  rw [hCm]
  exact hCA
/-- The selected intermediate equals the original intermediate on every
column whose horizontal tile belongs to the enlarged component's union. -/
theorem selectedIntermediate_eq_on_column (h : SosFinitePlanarHistory φ)
    (β : ℝ) (A : (h.enlargedGraph β).ConnectedComponent) (z : Square)
    (hR : 2 ≤ historyRadius β)
    (hface : SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈
      h.planarEnlargedComponentPattern β A) :
    ∀ k : ℤ, h.intermediate.1 (z.1, z.2, k) =
      (h.selectedIntermediate β A).1 (z.1, z.2, k) := by
  have hOld : h.intermediate.1 = sosPlanarPatchFamily 0 φ.spin h.outerDefects :=
    (sosPlanarPatchFamily_eq_of_realizes h.outerDefects h.outerSeparated h.outerPatch).symm
  intro k
  let c : Cube := (z.1, z.2, k)
  rw [hOld]
  unfold selectedIntermediate
  apply (sosPlanarPatchFamily_eq_of_changesRetained h.outerDefects
    (h.selectedOuterSubfamily β A) h.outerSeparated
    (h.selectedOuterSubfamily_separated β A) (Finset.filter_subset _ _) c ?_).symm
  intro d hd hchange
  have hselected := h.selectedOuter_contains_column_changes β A z hR hface
  apply Finset.mem_filter.mpr
  refine ⟨hd, ⟨hd, ?_⟩⟩
  apply hselected ⟨d, hd⟩ ⟨k, ?_⟩
  simpa [c] using hchange
/-- The selected original inner patch agrees with the original final state on
every column carried by the selected enlarged component. -/
theorem selectedOldFinal_eq_on_column (h : SosFinitePlanarHistory φ)
    (β : ℝ) (A : (h.enlargedGraph β).ConnectedComponent) (z : Square)
    (hR : 2 ≤ historyRadius β)
    (hface : SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈
      h.planarEnlargedComponentPattern β A) :
    ∀ k : ℤ,
      sosPlanarPatchFamily 1 h.intermediate.1 (h.selectedInnerSubfamily β A)
        (z.1,z.2,k) = h.finalState.1 (z.1,z.2,k) := by
  have hOld : h.finalState.1 = sosPlanarPatchFamily 1 h.intermediate.1 h.innerDefects :=
    (sosPlanarPatchFamily_eq_of_realizes h.innerDefects h.innerSeparated h.innerPatch).symm
  intro k
  rw [hOld]
  apply sosPlanarPatchFamily_eq_of_changesRetained h.innerDefects
    (h.selectedInnerSubfamily β A) h.innerSeparated
    (h.selectedInnerSubfamily_separated β A) (Finset.filter_subset _ _) _
  intro d hd hchange
  have hselected := h.selectedInner_contains_column_changes β A z hR hface
  apply Finset.mem_filter.mpr
  refine ⟨hd, ⟨hd, ?_⟩⟩
  apply hselected ⟨d, hd⟩ ⟨k, ?_⟩
  simpa using hchange
/-- The final state of the selected history is the whole-fiber rebase of the
original final state to its selected intermediate. -/
theorem selectedPlanarHistory_final_eq_rebase (h : SosFinitePlanarHistory φ)
    (β : ℝ) (A : (h.enlargedGraph β).ConnectedComponent) :
    (h.selectedPlanarHistory β A).finalState.1 =
      planarHistory_rebaseSpin 1
        (sosPlanarPatchFamily 1 h.intermediate.1 (h.selectedInnerSubfamily β A))
        h.intermediate.1
        (h.selectedIntermediate β A).1 := by
  let mid := h.selectedIntermediate β A
  let F := h.selectedInnerSubfamily β A
  let G := h.selectedInnerRebasedSubfamily β A
  have hρ : tetris 1 mid.1 = mid.1 := tetris_eq_self_of_antitone 1 mid.1
    (planarHistory_state_ends mid 1 (φ.ends 1)) (h.selectedIntermediate_antitoneOne β A)
  have hloc : ∀ d ∈ F, ∀ c,
      axisPlanePoint 1 c ∈ nbhd2 (axisDefectSupport 1 d.1.1 h.intermediate.1) →
        h.intermediate.1 c = mid.1 c := by
    intro d hd c hc
    obtain ⟨hd0, hkeep⟩ := (Finset.mem_filter.mp hd).2
    exact (h.selectedIntermediate_eq_on_innerNeighborhood β A
      ⟨d, hd0⟩ hkeep c hc).symm
  have hreal : SosFinitePlanarRealizes G
      (planarHistory_rebaseSpin 1 (sosPlanarPatchFamily 1 h.intermediate.1 F)
        h.intermediate.1 mid.1) := by
    have hFsep : SosFinitePlanarSeparated F := h.selectedInnerSubfamily_separated β A
    have hpF : SosFinitePlanarRealizes F
        (sosPlanarPatchFamily 1 h.intermediate.1 F) :=
      sosPlanarPatchFamily_realizes F hFsep
    exact planarHistory_rebaseFamily_realizes 1 h.intermediate.1 mid.1 F hρ
      (h.selectedIntermediate_antitoneTwo β A) hloc
      (sosPlanarPatchFamily 1 h.intermediate.1 F) hpF
  have hGsep : SosFinitePlanarSeparated G :=
    (h.selectedPlanarHistory β A).innerSeparated
  funext c
  by_cases hs : ∃ d ∈ G, axisPlanePoint 1 c ∈
      axisDefectSupport 1 d.1.1 mid.1
  · obtain ⟨d, hd, hds⟩ := hs
    change sosPlanarPatchFamily 1 mid.1 G c = _
    rw [sosPlanarPatchFamily_eq_on_member G hGsep d hd c hds]
    exact (hreal.1 d hd c hds).symm
  · have hnone : ∀ d ∈ G, axisPlanePoint 1 c ∉
        axisDefectSupport 1 d.1.1 mid.1 := by
      intro d hd hds
      exact hs ⟨d, hd, hds⟩
    change sosPlanarPatchFamily 1 mid.1 G c = _
    rw [sosPlanarPatchFamily_eq_off_support G c hnone]
    exact (hreal.2 c hnone).symm
/-- Deleting all other base components preserves both stage changes on every
column carried by an arbitrary enlarged planar component. -/
theorem selectedPlanarHistory_eq_on_column (h : SosFinitePlanarHistory φ)
    (β : ℝ) (A : (h.enlargedGraph β).ConnectedComponent) (z : Square)
    (hR : 2 ≤ historyRadius β)
    (hface : SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈
      h.planarEnlargedComponentPattern β A) :
    (∀ k : ℤ, h.intermediate.1 (z.1, z.2, k) =
      (h.selectedPlanarHistory β A).intermediate.1 (z.1, z.2, k)) ∧
    (∀ k : ℤ, h.finalState.1 (z.1, z.2, k) =
      (h.selectedPlanarHistory β A).finalState.1 (z.1, z.2, k)) := by
  refine ⟨?_, ?_⟩
  · exact h.selectedIntermediate_eq_on_column β A z hR hface
  · intro k
    let c : Cube := (z.1, z.2, k)
    have hmid := h.selectedIntermediate_eq_on_column β A z hR hface k
    have hOldFinal := h.selectedOldFinal_eq_on_column β A z hR hface k
    have hOldFinal' : sosPlanarPatchFamily 1 h.intermediate.1
        (h.selectedInnerSubfamily β A) c = h.finalState.1 c := by
      simpa [c] using hOldFinal
    have hreb : planarHistory_rebaseSpin 1
        (sosPlanarPatchFamily 1 h.intermediate.1 (h.selectedInnerSubfamily β A))
        h.intermediate.1
        (h.selectedIntermediate β A).1 c = h.finalState.1 c := by
      unfold planarHistory_rebaseSpin
      by_cases hs : axisPlanePoint 1 c ∈
          axisDefectSupport 1
            (sosPlanarPatchFamily 1 h.intermediate.1 (h.selectedInnerSubfamily β A))
            h.intermediate.1
      · simp [hs]
        exact hOldFinal'
      · have heq : h.finalState.1 c = h.intermediate.1 c := by
          have hno : sosPlanarPatchFamily 1 h.intermediate.1
              (h.selectedInnerSubfamily β A) c = h.intermediate.1 c := by
            by_contra hne
            exact hs (axisDefectSupport_of_spin_ne 1 _ _ c hne)
          exact hOldFinal'.symm.trans hno
        simp [hs]
        exact (h.selectedIntermediate_eq_on_column β A z hR hface k).symm.trans heq.symm
    have hfinal := congrFun (h.selectedPlanarHistory_final_eq_rebase β A) c
    exact hreb.symm.trans hfinal.symm

end SosFinitePlanarHistory

end
end TiltedIsing.Impl.Sos
end
/-! The constructor restricts both defect stages to `A.supp`; its agreement
lemma identifies the original and selected states on every carried column.
These are construction helpers rather than source-node declarations. -/

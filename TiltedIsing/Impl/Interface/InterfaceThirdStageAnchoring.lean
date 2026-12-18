-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceChangedCubeCover
public import TiltedIsing.Impl.Interface.InterfaceThirdStageTools

/-! # The third stage of a window history is anchored in a box of side `O(r)`

See the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]. For a third-stage cube one follows the
same-sign path up to its first agreement with the intermediate surface `𝒮` (in Lean `K.lower.finalSurface`,
the final surface of the two lower stages); such an exit exists since the changed set on the quotient is
finite, and at the exit a face of `𝒮` joins the prefix. The changes are therefore located
over the assigned diagonal component.

Setting.  `K` is a complete history, `A` a finite set of faces of the reference `φ` based in a coordinate box
`[L, U]` (widths at most `ω`), whose vertical-defect footprints are covered by `A` (`reps`), the confinement
embedding of the box on axis `2`, a window `W` covered by `A`, every atom of `K` having its expanded pattern in
`W`, and the two lower stages localized on the box window (`hlow`).  We prove that the third stage is localized
on the box `[L', U']` that enlarges `[L, U]` by `ω + 1` in the vertical direction:
`K.interface = K.lower.finalSurface` off the quotient image of `planarHistory_boxWindow L' U'`.

The argument is the source's first-exit path, made quantitative.  Let `a` be a changed cube of the third stage.
(1) Translate by a period so that its column lies in the vertical support sheet.  (2) Bubble-freeness gives a
same-sign `*`-path to the slab, where the interface and the final surface agree; `interface_firstExit` gives
the changed path from `a` to a changed cube `y` with a same-sign `*`-neighbour `e` agreeing with the final
surface.  (3) Anchor: the final surface has a face between `y` and `e`; both lie over box columns, where the
reference column dots are faces of `A` itself (`interfaceVerticalSupportSheet_dots`), so the height of `y` is
`O(ω)`.  (4) Backward along the path, every changed cube has its diagonal projection in a window
`diagWindow L U` modulo the diagonal period lattice (`interface_changedCube_cover`); consecutive projections
differ by at most two, so the period is `0` by `diagonalPeriods_small` (needs `4 ω + 12 < n`), whence the
diagonal projection of `a` lies in the window.  (5) The column of `a` is in the sheet, so the height of `a`
is `x - (x - z) = O(ω)`.

PROVEN here: `interfaceThirdStage_localized`.  Smallness is explicit: widths `≤ ω`, `4 ω + 12 < n`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

section Arithmetic

/-- The integer bound used for `*`-adjacent cubes: the squared distance at most two bounds each coordinate. -/
theorem starAdj_coord_abs_le {a b : Cube} (h : TiltedIsing.StarAdj a b) :
    |a.1 - b.1| ≤ 1 ∧ |a.2.1 - b.2.1| ≤ 1 ∧ |a.2.2 - b.2.2| ≤ 1 := by
  obtain ⟨-, hs⟩ := h
  have key : ∀ x : ℤ, x ^ 2 ≤ 2 → |x| ≤ 1 := by
    intro x hx
    by_contra h'
    push Not at h'
    have h2 : 2 ≤ |x| := by omega
    nlinarith [sq_abs x]
  refine ⟨key _ ?_, key _ ?_, key _ ?_⟩ <;>
    nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2.1 - b.2.1), sq_nonneg (a.2.2 - b.2.2)]

/-- A multiple of `N` of absolute value less than `N` is zero. -/
theorem int_mul_eq_zero_of_abs_lt (k N : ℤ) (hN : 0 < N) (h : |k * N| < N) : k = 0 := by
  by_contra hk
  have h1 : 1 ≤ |k| := Int.one_le_abs hk
  have h2 : N ≤ |k * N| := by
    rw [abs_mul, abs_of_pos hN]
    nlinarith
  omega

/-- The window of diagonal coordinates `(x - z, y - z)` of cubes `(x, y, z)` with `x, y, z` in the box `[L, U]`,
enlarged by two. -/
def diagWindow (L U : Fin 3 → ℤ) : Set HexCoord :=
  {u | L 0 - U 2 - 2 ≤ u.1 ∧ u.1 ≤ U 0 - L 2 + 2 ∧ L 1 - U 2 - 2 ≤ u.2 ∧ u.2 ≤ U 1 - L 2 + 2}

/-- **No wrap-around in the diagonal window.**  If `b` has its diagonal projection in the window, a `*`-neighbour
`a` of `b` has the projection of `a` in the window as soon as some translate of it by a diagonal period lies in
the window and `4 ω + 12 < n`. -/
theorem diagWindow_step (n Θ₁ Θ₂ : ℕ+) (L U : Fin 3 → ℤ) (ω : ℤ) (hω : ∀ j, U j - L j ≤ ω)
    (hn : 4 * ω + 12 < ((n : ℕ) : ℤ)) (a b : Cube) (hab : TiltedIsing.StarAdj a b)
    (hb : diagProj b ∈ diagWindow L U) (p : HexCoord)
    (ha : diagProj a - diagonalPeriods n Θ₁ Θ₂ p ∈ diagWindow L U) :
    diagProj a ∈ diagWindow L U := by
  obtain ⟨h1, h2, h3⟩ := starAdj_coord_abs_le hab
  have hω0 := hω 0
  have hω1 := hω 1
  have hω2 := hω 2
  have hp : p = 0 := by
    apply diagonalPeriods_small n Θ₁ Θ₂ (2 * ω + 6) (by omega) p
    · simp only [diagWindow, Set.mem_ofPred_eq, diagProj, Prod.fst_sub, Prod.snd_sub] at ha hb
      rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> omega
    · simp only [diagWindow, Set.mem_ofPred_eq, diagProj, Prod.fst_sub, Prod.snd_sub] at ha hb
      rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> omega
  subst hp
  simpa using ha

end Arithmetic

section Anchoring

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- The data of a box sheet: the faces `A` of the reference based in the box `[L, U]`, covering the footprints
of the vertical defects of `K`, with the confinement embedding of the box window on the vertical axis. -/
structure InterfaceAnchorHyp (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (A : Finset OrientedReferenceFace) (L U : Fin 3 → ℤ) : Prop where
  ref : (A : Set OrientedReferenceFace) ⊆ orientedReferenceFaces φ.1
  box : ∀ q ∈ A, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j
  reps : ∀ d ∈ K.verticalDefects,
    ∀ q ∈ axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.support)),
      ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q
  inj : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2)
    (nbhd2 (axisPlanePoint 2 '' (planarHistory_boxWindow L U : Set Cube)))

variable {K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ} {A : Finset OrientedReferenceFace}
  {L U : Fin 3 → ℤ}

theorem cubeBox_subset_boxWindow (L U : Fin 3 → ℤ) {c : Cube} (hc : c ∈ planarHistory_cubeBox L U) :
    c ∈ planarHistory_boxWindow L U := by
  unfold planarHistory_boxWindow
  rw [planarHistory_mem_cubeBox] at hc ⊢
  intro j
  have := hc j
  omega

theorem interfaceSheet_col_box (H : InterfaceAnchorHyp K A L U) {t : Square}
    (ht : t ∈ interfaceVerticalSupportSheet K A) :
    L 0 ≤ t.1 ∧ t.1 ≤ U 0 ∧ L 1 ≤ t.2 ∧ t.2 ≤ U 1 := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
  have hq' := (Finset.mem_filter.mp hq).1
  have h0 := H.box q hq' 0
  have h1 := H.box q hq' 1
  simp only [cubeCoord] at h0 h1
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩

theorem interfaceSheet_subset_window (H : InterfaceAnchorHyp K A L U) :
    (interfaceVerticalSupportSheet K A : Set Square) ⊆
      axisPlanePoint 2 '' (planarHistory_boxWindow L U : Set Cube) := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
  have hq' := (Finset.mem_filter.mp hq).1
  refine ⟨q.1.1, ?_, rfl⟩
  apply cubeBox_subset_boxWindow
  exact (planarHistory_mem_cubeBox L U _).mpr (H.box q hq')

/-- A cube over a column of the neighbourhood that is physically equivalent to a cube of the box window is
that cube (the axis-`2` column projection embeds). -/
theorem interface_window_eq_of_quotient (H : InterfaceAnchorHyp K A L U) (y b : Cube)
    (hy : axisPlanePoint 2 y ∈ nbhd2 (axisPlanePoint 2 '' (planarHistory_boxWindow L U : Set Cube)))
    (hb : b ∈ planarHistory_boxWindow L U)
    (hyb : (QuotientAddGroup.mk y : Cube ⧸ physicalLattice n Θ₁ Θ₂) = QuotientAddGroup.mk b) :
    y = b := by
  have hcol := physicalQuotient_eq_implies_axisQuotient_eq n Θ₁ Θ₂ 2 y b hyb
  have hbV : axisPlanePoint 2 b ∈
      nbhd2 (axisPlanePoint 2 '' (planarHistory_boxWindow L U : Set Cube)) :=
    mem_nbhd2_of_sqStarDist_le (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hb))
      (by simp [sqStarDist_eq_supDist])
  have hcol' : axisPlanePoint 2 y = axisPlanePoint 2 b := H.inj hy hbV hcol
  obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hyb
  have h1 : y.1 = b.1 := congrArg (fun z : Square => z.1) hcol'
  have h2 : y.2.1 = b.2.1 := congrArg (fun z : Square => z.2) hcol'
  have e1 : (y - b).1 = p.1 * ((n : ℕ) : ℤ) := by rw [← hp]; rfl
  have e2 : (y - b).2.1 = p.2 * ((n : ℕ) : ℤ) := by rw [← hp]; rfl
  have e3 : (y - b).2.2 = -(p.1 * ((Θ₁ : ℕ) : ℤ)) - p.2 * ((Θ₂ : ℕ) : ℤ) := by rw [← hp]; rfl
  have hn : (0 : ℤ) < ((n : ℕ) : ℤ) := by exact_mod_cast n.pos
  have hp1 : p.1 = 0 := by
    have : p.1 * ((n : ℕ) : ℤ) = 0 := by rw [← e1]; simp [h1]
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · omega
  have hp2 : p.2 = 0 := by
    have : p.2 * ((n : ℕ) : ℤ) = 0 := by rw [← e2]; simp [h2]
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · omega
  have : y - b = 0 := by
    ext
    · rw [e1, hp1]; simp
    · rw [e2, hp2]; simp
    · rw [e3, hp1, hp2]; simp
  exact sub_eq_zero.mp this

/-- Two columns of the sheet-and-neighbourhood in the same orbit of the vertical column lattice coincide. -/
theorem sheet_column_unique (t s u : Square)
    (hmk : (QuotientAddGroup.mk t : AxisSquareTorus n Θ₁ Θ₂ 2) = QuotientAddGroup.mk u)
    (ω : ℤ) (hts1 : |s.1 - t.1| ≤ ω) (hts2 : |s.2 - t.2| ≤ ω)
    (hsu1 : |s.1 - u.1| ≤ 1) (hsu2 : |s.2 - u.2| ≤ 1) (hn : ω + 1 < ((n : ℕ) : ℤ)) : t = u := by
  obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hmk
  have e1 : (t - u).1 = p.1 * ((n : ℕ) : ℤ) := by
    rw [← hp]; simp [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods]
  have e2 : (t - u).2 = p.2 * ((n : ℕ) : ℤ) := by
    rw [← hp]; simp [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods]
  have hn0 : (0 : ℤ) < ((n : ℕ) : ℤ) := by exact_mod_cast n.pos
  have hp1 : p.1 = 0 := by
    apply int_mul_eq_zero_of_abs_lt _ _ hn0
    rw [← e1]
    simp only [Prod.fst_sub]
    rw [abs_lt]; rw [abs_le] at hts1 hsu1
    constructor <;> omega
  have hp2 : p.2 = 0 := by
    apply int_mul_eq_zero_of_abs_lt _ _ hn0
    rw [← e2]
    simp only [Prod.snd_sub]
    rw [abs_lt]; rw [abs_le] at hts2 hsu2
    constructor <;> omega
  have : t - u = 0 := by
    ext
    · rw [e1, hp1]; simp
    · rw [e2, hp2]; simp
  exact sub_eq_zero.mp this

section Main

/-- The lower corner of the enlarged box: the vertical coordinate is lowered by `ω + 1`. -/
def interfaceBoxLower (L : Fin 3 → ℤ) (ω : ℤ) : Fin 3 → ℤ := Function.update L 2 (L 2 - ω - 1)

/-- The upper corner of the enlarged box: the vertical coordinate is raised by `ω + 1`. -/
def interfaceBoxUpper (U : Fin 3 → ℤ) (ω : ℤ) : Fin 3 → ℤ := Function.update U 2 (U 2 + ω + 1)

theorem interfaceBoxLower_zero (L : Fin 3 → ℤ) (ω : ℤ) : interfaceBoxLower L ω 0 = L 0 :=
  Function.update_of_ne (by decide) _ _

theorem interfaceBoxLower_one (L : Fin 3 → ℤ) (ω : ℤ) : interfaceBoxLower L ω 1 = L 1 :=
  Function.update_of_ne (by decide) _ _

theorem interfaceBoxLower_two (L : Fin 3 → ℤ) (ω : ℤ) : interfaceBoxLower L ω 2 = L 2 - ω - 1 :=
  Function.update_self _ _ _

theorem interfaceBoxUpper_zero (U : Fin 3 → ℤ) (ω : ℤ) : interfaceBoxUpper U ω 0 = U 0 :=
  Function.update_of_ne (by decide) _ _

theorem interfaceBoxUpper_one (U : Fin 3 → ℤ) (ω : ℤ) : interfaceBoxUpper U ω 1 = U 1 :=
  Function.update_of_ne (by decide) _ _

theorem interfaceBoxUpper_two (U : Fin 3 → ℤ) (ω : ℤ) : interfaceBoxUpper U ω 2 = U 2 + ω + 1 :=
  Function.update_self _ _ _

/-- One step of a changed same-sign path of the interface (the relation of `interface_firstExit`). -/
def interfaceChangedStep (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) (s : Bool) (a b : Cube) : Prop :=
  TiltedIsing.StarAdj a b ∧ K.interface b = s ∧ K.interface b ≠ K.lower.finalSurface b

variable (H : InterfaceAnchorHyp K A L U)

include H

/-- **Anchor of the first exit** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]): if a cube `y` over a sheet column has a `*`-neighbour `e`
on the other side of a face of the final surface, then `y` has height within two of the box. -/
theorem interfaceThirdStage_anchor
    (hlow : ∀ c : Cube, (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
        (planarHistory_boxWindow L U : Set Cube) → K.lower.finalSurface c = φ.1 c)
    (y e : Cube) (hy : axisPlanePoint 2 y ∈ (interfaceVerticalSupportSheet K A : Set Square))
    (hadj : TiltedIsing.StarAdj y e) (hne : K.lower.finalSurface y ≠ K.lower.finalSurface e) :
    L 2 - 2 ≤ y.2.2 ∧ y.2.2 ≤ U 2 + 2 := by
  by_contra hout
  obtain ⟨h1, h2, h3⟩ := starAdj_coord_abs_le hadj
  rw [abs_le] at h1 h2 h3
  have hTW := interfaceSheet_subset_window H
  have hyW : axisPlanePoint 2 y ∈
      nbhd2 (axisPlanePoint 2 '' (planarHistory_boxWindow L U : Set Cube)) :=
    mem_nbhd2_of_sqStarDist_le (hTW hy) (by simp [sqStarDist_eq_supDist])
  have hyN : axisPlanePoint 2 y ∈ nbhd2 (interfaceVerticalSupportSheet K A : Set Square) :=
    mem_nbhd2_of_sqStarDist_le hy (by simp [sqStarDist_eq_supDist])
  have heN : axisPlanePoint 2 e ∈ nbhd2 (interfaceVerticalSupportSheet K A : Set Square) :=
    mem_nbhd2_of_sqStarDist_le hy (by simp only [axisPlanePoint, sqStarDist_eq_supDist]; omega)
  have hNV : nbhd2 (interfaceVerticalSupportSheet K A : Set Square) ⊆
      nbhd2 (axisPlanePoint 2 '' (planarHistory_boxWindow L U : Set Cube)) :=
    planarHistory_nbhd2_mono hTW
  have heW := hNV heN
  have hAV : ∀ q ∈ A, axisPlanePoint 2 q.1.1 ∈
      nbhd2 (axisPlanePoint 2 '' (planarHistory_boxWindow L U : Set Cube)) := by
    intro q hq
    exact mem_nbhd2_of_sqStarDist_le (Set.mem_image_of_mem _ (Finset.mem_coe.mpr
      (cubeBox_subset_boxWindow L U ((planarHistory_mem_cubeBox L U _).mpr (H.box q hq)))))
      (by simp [sqStarDist_eq_supDist])
  have hg : AxisHeightGraph 2 φ.1 (fun v => charge (axisDefectSupport.axisFiber 2 φ.1 v)) :=
    axisHeightGraph_of_antitone 2 φ.1 hφ.2.2 ((planarHistory_reference φ hφ).ends 2)
  have hf : ∀ v ∈ nbhd2 (interfaceVerticalSupportSheet K A : Set Square),
      L 2 + 1 ≤ charge (axisDefectSupport.axisFiber 2 φ.1 v) ∧
        charge (axisDefectSupport.axisFiber 2 φ.1 v) ≤ U 2 + 1 := by
    intro v hv
    have hmem := interfaceVerticalSupportSheet_dots K A H.reps H.ref _ hAV hNV H.inj v hv
    have hb := H.box _ hmem 2
    have hc : cubeCoord (axisColumnCube 2 v (charge (axisDefectSupport.axisFiber 2 φ.1 v) - 1)) 2 =
        charge (axisDefectSupport.axisFiber 2 φ.1 v) - 1 := rfl
    simp only [axisColumnDot] at hb
    rw [hc] at hb
    omega
  have hcube : ∀ z : Cube, axisColumnCube 2 (axisPlanePoint 2 z) z.2.2 = z := by
    rintro ⟨a, b, c⟩; rfl
  have hφ' : ∀ z : Cube, φ.1 z = decide (z.2.2 <
      charge (axisDefectSupport.axisFiber 2 φ.1 (axisPlanePoint 2 z))) := by
    intro z
    have := hg (axisPlanePoint 2 z) z.2.2
    rwa [hcube z] at this
  have hy_notW : y ∉ planarHistory_boxWindow L U := by
    intro hm
    have := (planarHistory_mem_cubeBox _ _ y).mp hm 2
    simp only [cubeCoord] at this
    omega
  have he_notW : e ∉ planarHistory_boxWindow L U := by
    intro hm
    have := (planarHistory_mem_cubeBox _ _ e).mp hm 2
    simp only [cubeCoord] at this
    omega
  have hSy : K.lower.finalSurface y = φ.1 y := by
    apply hlow
    rintro ⟨b, hb, hbq⟩
    have hyb := interface_window_eq_of_quotient H y b hyW (Finset.mem_coe.mp hb) hbq.symm
    subst hyb
    exact hy_notW (Finset.mem_coe.mp hb)
  have hSe : K.lower.finalSurface e = φ.1 e := by
    apply hlow
    rintro ⟨b, hb, hbq⟩
    have heb := interface_window_eq_of_quotient H e b heW (Finset.mem_coe.mp hb) hbq.symm
    subst heb
    exact he_notW (Finset.mem_coe.mp hb)
  have hfy := hf _ hyN
  have hfe := hf _ heN
  apply hne
  rw [hSy, hSe, hφ' y, hφ' e]
  rcases (by omega : y.2.2 < L 2 - 2 ∨ U 2 + 2 < y.2.2) with h | h
  · rw [decide_eq_true (by omega), decide_eq_true (by omega)]
  · rw [decide_eq_false (by omega), decide_eq_false (by omega)]

/-- **Every changed cube of the third stage is covered modulo the diagonal periods.**  A cube where the interface
differs from the final surface has a period `p` with `diagProj a - diagonalPeriods p` in `diagWindow L U`:
either the cube is in the quotient image of the box window, or the final surface equals the reference there and
the covering `interface_changedCube_cover` applies. -/
theorem interface_changedCube_cov
    (hlow : ∀ c : Cube, (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
        (planarHistory_boxWindow L U : Set Cube) → K.lower.finalSurface c = φ.1 c)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWA : ∀ w ∈ W, ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = w)
    (hexp : ∀ G ∈ interfaceHistoryAtoms K, interfacePerturbedExpandedPattern G ⊆ W)
    (a : Cube) (ha : K.interface a ≠ K.lower.finalSurface a) :
    ∃ p : HexCoord, diagProj a - diagonalPeriods n Θ₁ Θ₂ p ∈ diagWindow L U := by
  by_cases hq : (QuotientAddGroup.mk a : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
        (planarHistory_boxWindow L U : Set Cube)
  · obtain ⟨b, hb, hba⟩ := hq
    obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hba.symm
    refine ⟨p, ?_⟩
    have hab : a = b + physicalPeriods n Θ₁ Θ₂ p := by rw [hp]; abel
    have hd : diagProj a - diagonalPeriods n Θ₁ Θ₂ p = diagProj b := by
      rw [hab, diagProj_add_physicalPeriods]; abel
    rw [hd]
    have hb' := (planarHistory_mem_cubeBox _ _ b).mp (Finset.mem_coe.mp hb)
    have b0 := hb' 0
    have b1 := hb' 1
    have b2 := hb' 2
    simp only [cubeCoord] at b0 b1 b2
    simp only [diagWindow, Set.mem_ofPred_eq, diagProj]
    omega
  · have hSa := hlow a hq
    have hne : K.interface a ≠ φ.1 a := by rw [← hSa]; exact ha
    obtain ⟨r, hrA, p, h1, h2⟩ := interface_changedCube_cover K A W hWA hexp a hne
    refine ⟨p, ?_⟩
    have b0 := H.box r hrA 0
    have b1 := H.box r hrA 1
    have b2 := H.box r hrA 2
    simp only [cubeCoord] at b0 b1 b2
    rw [abs_le] at h1 h2
    simp only [diagWindow, Set.mem_ofPred_eq, diagProj, Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
    omega

/-- **The third stage of a window history is localized on a box of side `O(ω)`** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
Fix a torus, a complete history `K`, a finite set `A` of faces of the reference based in the box `[L, U]` of
widths at most `ω` (`H`), a window `W` each of whose faces is the quotient of a face of `A`, with the expanded
pattern of every atom of `K` in `W` (`hexp`), the two lower stages localized on the box window (`hlow`), and
`4 ω + 12 < n`.  Then the interface equals the final surface off the quotient image of the box window of the
enlarged box `[L', U']` (the vertical coordinate enlarged by `ω + 1`). -/
theorem interfaceThirdStage_localized (ω : ℤ) (hω : ∀ j, U j - L j ≤ ω)
    (hn : 4 * ω + 12 < ((n : ℕ) : ℤ))
    (hlow : ∀ c : Cube, (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
        (planarHistory_boxWindow L U : Set Cube) → K.lower.finalSurface c = φ.1 c)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWA : ∀ w ∈ W, ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = w)
    (hexp : ∀ G ∈ interfaceHistoryAtoms K, interfacePerturbedExpandedPattern G ⊆ W) :
    InterfaceThirdStageLocalized K
      (planarHistory_boxWindow (interfaceBoxLower L ω) (interfaceBoxUpper U ω)) := by
  intro c hc
  by_contra hne
  obtain ⟨M, hI, hbf⟩ := K.interfaceAdmissible
  obtain ⟨M', hS⟩ := K.lower.finalPeriodic
  obtain ⟨x, hxT, hxne, hxc⟩ := planarHistory_periodicCylinder_change_representative
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 2 K.lower.finalSurface K.interface
    (interfaceVerticalSupportSheet K A : Set Square)
    (fun p c' => ⟨tiltedConfigs_periodic_physicalPeriod hI p c',
      tiltedConfigs_periodic_physicalPeriod hS p c'⟩)
    (fun c' hc' => interfaceInterface_eq_off_sheet K A H.reps c' hc') c hne
  -- the same-sign path to the slab and its first exit
  obtain ⟨c', hr, hslab⟩ := hbf x
  have hagree : K.interface c' = K.lower.finalSurface c' := by
    by_cases hIx : K.interface x = true
    · simp only [hIx] at hslab
      have h1 := hI.2.1 c' hslab
      have h2 := (tetris_preserves_slabs n Θ₁ Θ₂ M K.interface hI 2).1 c' hslab
      rw [K.verticalTetris] at h2
      rw [h1, h2]
    · simp only [hIx] at hslab
      have h1 := hI.2.2 c' hslab
      have h2 := (tetris_preserves_slabs n Θ₁ Θ₂ M K.interface hI 2).2 c' hslab
      rw [K.verticalTetris] at h2
      rw [h1, h2]
  obtain ⟨y, e, hxy, hyc, hye, hes, hed⟩ :=
    interface_firstExit K.interface K.lower.finalSurface x hxne ⟨c', hr, hagree⟩
  have hxy' : Relation.ReflTransGen (interfaceChangedStep K (K.interface x)) x y := hxy
  have hsign : ∀ b, Relation.ReflTransGen (interfaceChangedStep K (K.interface x)) x b →
      K.interface b = K.interface x := by
    intro b hb
    induction hb with
    | refl => rfl
    | tail _ hab _ => exact hab.2.1
  have hyI := hsign y hxy'
  have hSyne : K.lower.finalSurface y ≠ K.lower.finalSurface e := by
    intro h
    apply hyc
    rw [hyI, ← hes, hed, h]
  -- backward induction along the changed path
  have key : ∀ a, Relation.ReflTransGen (interfaceChangedStep K (K.interface x)) a y →
      axisPlanePoint 2 a ∈ (interfaceVerticalSupportSheet K A : Set Square) →
      K.interface a ≠ K.lower.finalSurface a → diagProj a ∈ diagWindow L U := by
    intro a hra
    induction hra using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hcol _
      have hz := interfaceThirdStage_anchor H hlow y e hcol hye hSyne
      obtain ⟨c0, c1, c2, c3⟩ := interfaceSheet_col_box H hcol
      simp only [diagWindow, Set.mem_ofPred_eq, diagProj]
      simp only [axisPlanePoint] at c0 c1 c2 c3
      have hω2 := hω 2
      omega
    | head hab hbc ih =>
      rename_i a b
      intro hcol hach
      have hbch : K.interface b ≠ K.lower.finalSurface b := hab.2.2
      have hbcol : axisPlanePoint 2 b ∈ (interfaceVerticalSupportSheet K A : Set Square) := by
        by_contra hnot
        have hnot' : (QuotientAddGroup.mk (axisPlanePoint 2 b) : AxisSquareTorus n Θ₁ Θ₂ 2) ∉
            (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) ''
              (interfaceVerticalSupportSheet K A : Set Square) := by
          rintro ⟨t, ht, hmk⟩
          apply hnot
          have hat := interfaceSheet_col_box H hcol
          have htt := interfaceSheet_col_box H ht
          simp only [axisPlanePoint] at hat
          obtain ⟨s1, s2, s3⟩ := starAdj_coord_abs_le hab.1
          have hω0 := hω 0
          have hω1 := hω 1
          have hteq : t = axisPlanePoint 2 b := by
            apply sheet_column_unique t (axisPlanePoint 2 a) (axisPlanePoint 2 b) hmk ω
            · simp only [axisPlanePoint]; rw [abs_le]; omega
            · simp only [axisPlanePoint]; rw [abs_le]; omega
            · simp only [axisPlanePoint]; exact s1
            · simp only [axisPlanePoint]; exact s2
            · have : (0 : ℤ) ≤ ((n : ℕ) : ℤ) := by positivity
              omega
          rw [← hteq]; exact ht
        exact hbch (interfaceInterface_eq_off_sheet K A H.reps b hnot')
      have hb := ih hbcol hbch
      obtain ⟨p, hp⟩ := interface_changedCube_cov H hlow W hWA hexp a hach
      exact diagWindow_step n Θ₁ Θ₂ L U ω hω hn a b hab.1 hb p hp
  have hdiag := key x hxy' hxT hxne
  obtain ⟨c0, c1, c2, c3⟩ := interfaceSheet_col_box H hxT
  simp only [axisPlanePoint] at c0 c1 c2 c3
  apply hc
  refine ⟨x, ?_, hxc⟩
  rw [Finset.mem_coe, planarHistory_boxWindow, planarHistory_mem_cubeBox]
  intro j
  have hω0 := hω 0
  simp only [diagWindow, Set.mem_ofPred_eq, diagProj] at hdiag
  fin_cases j
  · show interfaceBoxLower L ω 0 - 1 ≤ x.1 ∧ x.1 ≤ interfaceBoxUpper U ω 0 + 1
    rw [interfaceBoxLower_zero, interfaceBoxUpper_zero]
    omega
  · show interfaceBoxLower L ω 1 - 1 ≤ x.2.1 ∧ x.2.1 ≤ interfaceBoxUpper U ω 1 + 1
    rw [interfaceBoxLower_one, interfaceBoxUpper_one]
    omega
  · show interfaceBoxLower L ω 2 - 1 ≤ x.2.2 ∧ x.2.2 ≤ interfaceBoxUpper U ω 2 + 1
    rw [interfaceBoxLower_two, interfaceBoxUpper_two]
    omega

end Main

end Anchoring

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceThirdStage_localized`

Source: `lem:interface-perturbed-anchored-lifting` (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]), anchoring the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]: first-exit path of a
third-step changed cube (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]), expanded footprints containing the projections of all changed cubes
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]), transition heights, which the paper leaves unrestricted (after eq. (3.33) [`eq:interface-perturbed-expanded-footprint`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] covers a distant transition), here bounded by `O(ω)`.
Lean: fix a torus `(n, Θ₁, Θ₂)`, a monotone reference `φ`, a complete history `K`, a finite set `A` of reference
faces based in a coordinate box `[L, U]` with the footprints of the vertical defects of `K` covered by `A` and the
confinement embedding of the box window on the vertical axis (`H : InterfaceAnchorHyp K A L U`), an integer `ω`
bounding the widths of the box, `4 ω + 12 < n` (`hn`), the two lower stages localized on the box window (`hlow`,
discharged by `interfaceWindow_lower_localization`), a window `W` of faces each the quotient of a face of `A`
(`hWA`), every atom of `K` having its expanded pattern in `W` (`hexp`).  Conclusion: off the quotient image of
`planarHistory_boxWindow (interfaceBoxLower L ω) (interfaceBoxUpper U ω)` the interface equals the final surface.
Quantifier order: torus, history, faces, box, `ω`, smallness, lower localization, window, expanded patterns.
Constant dependence: the enlarged box has widths `≤ 3 ω + 2`; the only smallness is `4 ω + 12 < n` (and the
chart's `w + 14 < c n` at the consumer).  Premises and where they are discharged: `H.ref, H.box` by the choice
`A = planarHistory_windowFaceMask φ.1 (cubeBox L U)`; `H.reps` by `interface_verticalFootprint_window` and `hWA`;
`H.inj` by `interfaceBox_transverseEmbedding` (axis `2`); `hlow` by `interfaceWindow_lower_localization`; `hexp`
by the `cover` clause of the enlargement and the window condition (`InterfaceWindowHistoryLocalization`).
Not a source-facing statement itself: a proof ingredient of `hloc` (the anchoring).
-/

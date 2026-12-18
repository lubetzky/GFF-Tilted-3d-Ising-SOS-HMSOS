-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockGasCollars
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOldFaceLift
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOwnerSliceReadout
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockCollarFaces
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerAnchors
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockFirstExit
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerCollars
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorActivity
import TiltedIsing.Impl.Sos.PositiveBudgetLayerSums
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryBudget
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSorting
import TiltedIsing.Impl.Interface.GraphSurfaceFootprint
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourTransfer
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Forward transfer of the full owner footprints of a copied block -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourTransferRegion

/-- A destination owner face is read back when its two column representatives
can be moved into the anchored collars by a common destination period.
This includes every sorting dot and every wall incident to a one-square
neighborhood of an anchored change. The only remaining possible obstruction
has two translated collar centers at distance exactly five. When the two
period maps agree, every destination face is read back (§3.1 [`sec:hmsos`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
def AuxiliaryOwnerFootprintPullback {L : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L) (W : Set HexVertex) (i : Fin 3)
    (A D : Cube) (ρ ρ' : Cube → Bool) (V V' : Set Square)
    (anchored : Cube → Prop) : Prop :=
  ∀ f : OrientedReferenceFace, f ∈ axisReferenceFootprint i ρ' V' →
    (matchingPeriodHom M = matchingPeriodHom N ∨ f.1.2 = i ∨ (∃ l : L,
      (∀ x ∈ ({f.1.1, f.1.1 + TiltedIsing.unitVec f.1.2} : Set Cube),
        ∃ c : Cube, anchored c ∧
          axisProjection i (x - matchingPeriodHom N l + D) ∈ nbhd2 {axisPlanePoint i c}) ∨
      (∃ (c : Cube), anchored c ∧
        ∃ x ∈ ({f.1.1, f.1.1 + TiltedIsing.unitVec f.1.2} : Set Cube),
          sqStarDist (axisProjection i (x - matchingPeriodHom N l + D)) (axisPlanePoint i c) ≤ 1)) ∨
      ¬ ∃ (c c' : Cube) (l k : L), anchored c ∧ anchored c' ∧
        axisProjection i (f.1.1 - matchingPeriodHom N l + D) ∈ nbhd2 {axisPlanePoint i c} ∧
        axisProjection i (f.1.1 + TiltedIsing.unitVec f.1.2 - matchingPeriodHom N k + D) ∈
          nbhd2 {axisPlanePoint i c'} ∧
        sqStarDist (axisPlanePoint i c)
          (axisPlanePoint i c' + axisProjection i (matchingPeriodHom N (k - l))) = 5) →
    ∃ (l : L) (q : OrientedReferenceFace), IsWBond W q.1 ∧
      q ∈ axisReferenceFootprint i ρ V ∧
      (interfaceTranslateBond (A - D + matchingPeriodHom N l) q.1, q.2) = f

private theorem axisProjection_add_unit_same (i : Fin 3) (c : Cube) :
    axisProjection i (c + TiltedIsing.unitVec i) = axisProjection i c := by
  rw [map_add, show axisProjection i (TiltedIsing.unitVec i) = 0 by fin_cases i <;> rfl, add_zero]

private theorem squareStep_mem_collar (v w z : Square)
    (hclose : sqStarDist v z ≤ 1) (hstep : sqStarDist w v ≤ 1) :
    w ∈ nbhd2 {z} := by
  apply mem_nbhd2_of_sqStarDist_le (a := z) (by simp)
  simp only [sqStarDist_eq_supDist, max_le_iff] at hclose hstep ⊢
  exact ⟨by omega, by omega⟩

private theorem overlappingCollars (a b u : Square) (h : sqStarDist a (b + u) ≤ 4) :
    ∃ w ∈ nbhd2 {b}, w + u ∈ nbhd2 {a} := by
  let w : Square := (max (a.1 - 2) ((b + u).1 - 2) - u.1,
    max (a.2 - 2) ((b + u).2 - 2) - u.2)
  simp only [sqStarDist_eq_supDist, max_le_iff, Prod.fst_add, Prod.snd_add] at h
  refine ⟨w, mem_nbhd2_of_sqStarDist_le (a := b) (by simp) ?_,
    mem_nbhd2_of_sqStarDist_le (a := a) (by simp) ?_⟩ <;>
    simp only [sqStarDist_eq_supDist, max_le_iff, w, Prod.fst_add, Prod.snd_add] <;>
    constructor <;> omega

private theorem collarCenters_dist_le_five (a b u x y : Square)
    (hx : x ∈ nbhd2 {a}) (hy : y ∈ nbhd2 {b})
    (hstep : sqStarDist (y + u) x ≤ 1) : sqStarDist a (b + u) ≤ 5 := by
  obtain ⟨c, hc, hx⟩ := mem_nbhd2_exists hx
  obtain ⟨d, hd, hy⟩ := mem_nbhd2_exists hy
  rw [Set.mem_singleton_iff] at hc hd
  subst c d
  simp only [sqStarDist_eq_supDist, max_le_iff, Prod.fst_add, Prod.snd_add] at hx hy hstep ⊢
  exact ⟨by omega, by omega⟩

private theorem projectedFaceEndpoints_dist_le_one (i : Fin 3) (f : OrientedReferenceFace)
    (u : Cube) {x y : Cube}
    (hx : x ∈ ({f.1.1, f.1.1 + TiltedIsing.unitVec f.1.2} : Set Cube))
    (hy : y ∈ ({f.1.1, f.1.1 + TiltedIsing.unitVec f.1.2} : Set Cube)) :
    sqStarDist (axisProjection i (y + u)) (axisProjection i (x + u)) ≤ 1 := by
  rcases f with ⟨⟨v, j⟩, b⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
  · simp [sqStarDist_eq_supDist]
  · rw [add_right_comm v]
    fin_cases i <;> fin_cases j <;>
      simp [sqStarDist_eq_supDist, axisProjection, axisPlanePoint, TiltedIsing.unitVec, Prod.add_def]
  · rw [add_right_comm v]
    fin_cases i <;> fin_cases j <;>
      simp [sqStarDist_eq_supDist, axisProjection, axisPlanePoint, TiltedIsing.unitVec, Prod.add_def]
  · simp [sqStarDist_eq_supDist]

private theorem ownerFootprint_pullback {L : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L) (P : TorusPartialMatching L) (root : P.liftSupport)
    (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N)
    (i : Fin 3) {τ τ' σ ρ ρ' : Cube → Bool}
    {F : Finset (CylAxisDefect (matchingPeriodHom M) i τ)}
    {F' : Finset (CylAxisDefect (matchingPeriodHom N) i τ')}
    {e : ↥F ≃ ↥F'} {A D : Cube}
    (hm : AuxiliaryOwnerCollarMatch i e σ (P.liftComponent root) A D)
    (hm' : ownerCollarMembershipAgrees i e σ (P.liftComponent root) A D)
    {h : Square → ℤ} (hg : AxisHeightGraph i ρ h)
    (ho : AntitoneIn i ρ') (hp : CylPeriodic (matchingPeriodHom N) ρ')
    (hcopy : ∀ c, MeetsW (P.liftComponent root) c → ρ' (c + (A - D)) = ρ c)
    (hdot : ∀ c, IsWCube (P.liftComponent root) c → σ (c - A) ≠ τ (c - A) →
      ∀ w ∈ nbhd2 {axisPlanePoint i c},
        IsWBond (P.liftComponent root)
          (axisColumnDot i (w - axisProjection i A) (h (w - axisProjection i A))).1)
    (d : ↥F)
    (hsupport : ∀ f ∈ axisReferenceFootprint i ρ
        (nbhd2 (cylAxisSupportLift (matchingPeriodHom M) i d.val.support)),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftSupport) :
    AuxiliaryOwnerFootprintPullback M N (P.liftComponent root) i A D ρ ρ'
      (nbhd2 (cylAxisSupportLift (matchingPeriodHom M) i d.val.support))
      (nbhd2 (cylAxisSupportLift (matchingPeriodHom N) i (e d).val.support))
      (fun c => IsWCube (P.liftComponent root) c ∧ σ (c - A) ≠ τ (c - A)) := by
  let G := matchingPeriodHom N
  let W := P.liftComponent root
  let V := nbhd2 (cylAxisSupportLift (matchingPeriodHom M) i d.val.support)
  let V' := nbhd2 (cylAxisSupportLift G i (e d).val.support)
  intro f hf hcharts
  let P₀ (c : Cube) := IsWCube W c ∧ σ (c - A) ≠ τ (c - A)
  let step (l : L) := A - D + G l
  let col (l : L) (x : Cube) := axisProjection i (x - step l)
  let chart (l : L) (x : Cube) :=
    ∃ c, P₀ c ∧ axisProjection i (x - G l + D) ∈ nbhd2 {axisPlanePoint i c}
  let dot (z : Square) := IsWBond W (axisColumnDot i z (h z)).1
  let x₀ := f.1.1
  let x₁ := x₀ + TiltedIsing.unitVec f.1.2
  have aligned (x : Cube) (hx : axisProjection i x ∈ V') : ∃ l, chart l x := by
    obtain ⟨c, w, hc, hw, hwEq⟩ := ((hm d).2.1 _).mp hx
    obtain ⟨l, hl⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hwEq
    change axisProjection i (G l) = axisProjection i x - (w - axisProjection i D) at hl
    refine ⟨l, c, ⟨hc.1, hc.2.1⟩, ?_⟩
    rwa [map_add, map_sub, hl, show axisProjection i x -
      (axisProjection i x - (w - axisProjection i D)) + axisProjection i D = w by abel]
  have fromChart (l : L) (x : Cube) (hx : axisProjection i x ∈ V') (hc : chart l x) :
      col l x ∈ V ∧ dot (col l x) := by
    obtain ⟨c, hc, hz⟩ := hc
    let z := axisProjection i (x - G l + D)
    have ez : z - axisProjection i A = col l x := by
      simp only [z, col, step, map_add, map_sub]
      abel
    have hq' : z - axisProjection i D ∈ V' := by
      apply ((hm d).2.1 _).mpr
      obtain ⟨y, w, hy, hw, he⟩ := ((hm d).2.1 _).mp hx
      refine ⟨y, w, hy, hw, ?_⟩
      trans (QuotientAddGroup.mk (axisProjection i x) : CylAxisSquareTorus G i)
      · apply QuotientAddGroup.eq_iff_sub_mem.mpr
        refine ⟨-l, ?_⟩
        change axisProjection i (G (-l)) = z - axisProjection i D - axisProjection i x
        simp only [z, map_neg, map_add, map_sub]
        abel
      · exact he
    have hsrc := (hm' d c hc.1 hc.2 z hz).mpr hq'
    have hd := hdot c hc.1 hc.2 z hz
    rw [ez] at hsrc hd
    exact ⟨hsrc, hd⟩
  have data : ∃ l, col l x₀ ∈ V ∧ col l x₁ ∈ V ∧ dot (col l x₀) := by
    rcases hcharts with he | hi | hs | hseam
    · obtain ⟨l, hl⟩ := aligned x₀ hf.2.1
      obtain ⟨h₀, hd⟩ := fromChart l x₀ hf.2.1 hl
      refine ⟨l, h₀, ?_, hd⟩
      apply ((hm d).1 _).mpr
      obtain ⟨c, w, hc, hw, hqw⟩ := ((hm d).2.1 _).mp hf.2.2
      obtain ⟨k, hk⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hqw
      change axisProjection i (G k) = axisProjection i x₁ - (w - axisProjection i D) at hk
      refine ⟨c, w, hc, hw, QuotientAddGroup.eq_iff_sub_mem.mpr ⟨k - l, ?_⟩⟩
      change axisProjection i (matchingPeriodHom M (k - l)) = col l x₁ - (w - axisProjection i A)
      rw [he]
      simp only [col, step, map_sub, map_add]
      rw [hk]
      abel
    · obtain ⟨l, c, hc, hw⟩ := aligned x₀ hf.2.1
      have hsame : axisProjection i (x₁ - G l + D) = axisProjection i (x₀ - G l + D) := by
        have he : axisProjection i x₁ = axisProjection i x₀ := by
          dsimp only [x₁]
          rw [hi, axisProjection_add_unit_same]
        simp only [map_add, map_sub, he]
      have h₁ := fromChart l x₁ hf.2.2 ⟨c, hc, hsame.symm ▸ hw⟩
      have h₀ := fromChart l x₀ hf.2.1 ⟨c, hc, hw⟩
      exact ⟨l, h₀.1, h₁.1, h₀.2⟩
    · obtain ⟨l, ht | ⟨c, hc, x, hx, ht⟩⟩ := hs
      · have h₀ := fromChart l x₀ hf.2.1 (ht x₀ (by simp [x₀]))
        have h₁ := fromChart l x₁ hf.2.2 (ht x₁ (by simp [x₁, x₀]))
        exact ⟨l, h₀.1, h₁.1, h₀.2⟩
      · have hchart (y : Cube) (hy : y ∈ ({x₀, x₁} : Set Cube)) : chart l y := by
          refine ⟨c, hc, squareStep_mem_collar _ _ _ ht ?_⟩
          simpa only [sub_eq_add_neg, add_assoc] using
            projectedFaceEndpoints_dist_le_one i f (-G l + D) hx hy
        have h₀ := fromChart l x₀ hf.2.1 (hchart x₀ (by simp))
        have h₁ := fromChart l x₁ hf.2.2 (hchart x₁ (by simp))
        exact ⟨l, h₀.1, h₁.1, h₀.2⟩
    · obtain ⟨l, c, hc, hx⟩ := aligned x₀ hf.2.1
      obtain ⟨k, c', hc', hy⟩ := aligned x₁ hf.2.2
      let u := axisProjection i (G (k - l))
      have hstep : sqStarDist (axisProjection i (x₁ - G k + D) + u)
          (axisProjection i (x₀ - G l + D)) ≤ 1 := by
        have he : axisProjection i (x₁ - G k + D) + u =
            axisProjection i (x₁ - G l + D) := by
          simp only [u, map_sub, map_add]
          abel
        rw [he]
        simpa only [sub_eq_add_neg, add_assoc] using
          projectedFaceEndpoints_dist_le_one i f (-G l + D)
            (show x₀ ∈ ({f.1.1, f.1.1 + TiltedIsing.unitVec f.1.2} : Set Cube) by simp [x₀])
            (show x₁ ∈ ({f.1.1, f.1.1 + TiltedIsing.unitVec f.1.2} : Set Cube) by simp [x₁, x₀])
      have hdist := collarCenters_dist_le_five (axisPlanePoint i c) (axisPlanePoint i c') u
        _ _ hx hy hstep
      have hne : sqStarDist (axisPlanePoint i c) (axisPlanePoint i c' + u) ≠ 5 :=
        fun he => hseam ⟨c, c', l, k, hc, hc', hx, hy, he⟩
      have hov : sqStarDist (axisPlanePoint i c) (axisPlanePoint i c' + u) ≤ 4 := by omega
      obtain ⟨w, hw, hz⟩ := overlappingCollars (axisPlanePoint i c)
          (axisPlanePoint i c') (axisProjection i (G (k - l))) hov
      let z := w + axisProjection i (G (k - l))
      let w' := w - axisProjection i A
      let z' := z - axisProjection i A
      have hzd := hdot c hc.1 hc.2 z hz
      have hwd := hdot c' hc'.1 hc'.2 w hw
      have he : w' + axisProjection i (G (k - l)) = z' := by
        dsimp [w', z', z]
        abel
      have hp' := (lowerCollar_period M N P hP hM hN root i hg hp hzd hwd
        (anchoredColumn_eq i z' hg ho hcopy hzd)
        (anchoredColumn_eq i w' hg ho hcopy hwd) (k - l) he).2
      have h₀ := fromChart l x₀ hf.2.1 ⟨c, hc, hx⟩
      have h₁ := fromChart k x₁ hf.2.2 ⟨c', hc', hy⟩
      refine ⟨l, h₀.1, ?_, h₀.2⟩
      apply ((hm d).1 _).mpr
      obtain ⟨y, v, hy₀, hv, hev⟩ := ((hm d).1 _).mp h₁.1
      obtain ⟨j, hj⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hev
      refine ⟨y, v, hy₀, hv, QuotientAddGroup.eq_iff_sub_mem.mpr ⟨j + (k - l), ?_⟩⟩
      change axisProjection i (matchingPeriodHom M j) = col k x₁ -
        (v - axisProjection i A) at hj
      change axisProjection i (matchingPeriodHom M (j + (k - l))) = col l x₁ -
        (v - axisProjection i A)
      simp only [map_add, hj, hp', col, step, map_sub]
      abel
  obtain ⟨l, hx, hy, hdx⟩ := data
  let t := step l
  let q : OrientedReferenceFace := (interfaceTranslateBond (-t) f.1, f.2)
  have fq : (interfaceTranslateBond t q.1, q.2) = f := by
    rcases f with ⟨⟨x, j⟩, tag⟩
    simp [q, interfaceTranslateBond, add_assoc]
  have hdy : dot (col l x₁) := by
    have hstep : x₁ - t = x₀ - t + TiltedIsing.unitVec f.1.2 := by
      dsimp [x₁]
      abel
    by_cases hi : i = f.1.2
    · have he : col l x₁ = col l x₀ := by
        change axisProjection i (x₁ - t) = axisProjection i (x₀ - t)
        rw [hstep, ← hi, axisProjection_add_unit_same]
      rwa [he]
    · have he : col l x₁ = axisColumnNeighbor i f.1.2 (col l x₀) := by
        change axisPlanePoint i (x₁ - t) = axisColumnNeighbor i f.1.2 (axisPlanePoint i (x₀ - t))
        symm
        rw [← axisColumnCube_plane i (axisColumnNeighbor i f.1.2 (axisPlanePoint i (x₀ - t)))
            (cubeCoord (x₀ - t) i), axisColumnCube_neighbor i f.1.2 hi, axisColumnCube_eta, hstep]
      rw [he] at hy ⊢
      exact facePath_in_lift_of_supported P root hsupport
        (axisReferenceFootprint_neighborDots i f.1.2 hi ρ h hg V (col l x₀) hx hy) hdx
  have spin (x : Cube) (hd : dot (col l x)) : ρ' x = ρ (x - t) := by
    have hspin := anchoredColumn_eq i (col l x) hg ho hcopy hd (cubeCoord (x - t) i)
    change ρ' (axisColumnCube i (axisPlanePoint i (x - t)) (cubeCoord (x - t) i) +
      (A - D)) = ρ (axisColumnCube i (axisPlanePoint i (x - t)) (cubeCoord (x - t) i)) at hspin
    rw [axisColumnCube_eta] at hspin
    have ex : x = (x - t + (A - D)) + G l := by dsimp [t, step]; abel
    conv_lhs => rw [ex, hp]
    exact hspin
  have eq₁ : q.1.1 = f.1.1 - t := rfl
  have eq₂ : q.1.1 + TiltedIsing.unitVec q.1.2 = f.1.1 + TiltedIsing.unitVec f.1.2 - t := by
    change f.1.1 + -t + TiltedIsing.unitVec f.1.2 = _
    rw [add_right_comm, sub_eq_add_neg]
  have hqRef : q ∈ orientedReferenceFaces ρ := by
    change ρ q.1.1 ≠ ρ (q.1.1 + TiltedIsing.unitVec q.1.2) ∧ ρ q.1.1 = f.2
    rw [eq₂, eq₁, ← spin x₀ hdx, ← spin x₁ hdy]
    exact hf.1
  have hq : q ∈ axisReferenceFootprint i ρ V := ⟨hqRef, eq₁.symm ▸ hx, eq₂.symm ▸ hy⟩
  have path := axisReferenceFootprint_faceToDot i ρ h hg V q hq
  have hqW := facePath_in_lift_of_supported P root hsupport path.symm
    (show IsWBond W (axisColumnDot i (axisPlanePoint i q.1.1) (h (axisPlanePoint i q.1.1))).1 from hdx)
  exact ⟨l, q, hqW, hq, fq⟩

private theorem ownerFootprint_forward {L : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L) (P : TorusPartialMatching L)
    (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N) (root : P.liftSupport)
    (i : Fin 3) {τ τ' σ ρ ρ' : Cube → Bool}
    {F : Finset (CylAxisDefect (matchingPeriodHom M) i τ)}
    {F' : Finset (CylAxisDefect (matchingPeriodHom N) i τ')}
    {e : ↥F ≃ ↥F'} {A D : Cube}
    (hm : AuxiliaryOwnerCollarMatch i e σ (P.liftComponent root) A D)
    {h : Square → ℤ} (hg : AxisHeightGraph i ρ h)
    (hp : CylPeriodic (matchingPeriodHom M) ρ)
    (hdot : ∀ c, IsWCube (P.liftComponent root) c → σ (c - A) ≠ τ (c - A) →
      ∀ w ∈ nbhd2 {axisPlanePoint i c},
        IsWBond (P.liftComponent root)
          (axisColumnDot i (w - axisProjection i A) (h (w - axisProjection i A))).1)
    (d : ↥F)
    (hsupport : ∀ f ∈ axisReferenceFootprint i ρ
        (nbhd2 (cylAxisSupportLift (matchingPeriodHom M) i d.val.support)),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftSupport)
    (hface : ∀ f : OrientedReferenceFace, IsWBond (P.liftComponent root) f.1 →
      f ∈ orientedReferenceFaces ρ →
      (interfaceTranslateBond (A - D) f.1, f.2) ∈ orientedReferenceFaces ρ')
    (f : OrientedReferenceFace) (hfW : IsWBond (P.liftComponent root) f.1)
    (hf : f ∈ axisReferenceFootprint i ρ
      (nbhd2 (cylAxisSupportLift (matchingPeriodHom M) i d.val.support))) :
    (interfaceTranslateBond (A - D) f.1, f.2) ∈ axisReferenceFootprint i ρ'
      (nbhd2 (cylAxisSupportLift (matchingPeriodHom N) i (e d).val.support)) := by
  let W := P.liftComponent root
  let V := nbhd2 (cylAxisSupportLift (matchingPeriodHom M) i d.val.support)
  have copySquare (z : Square) (hz : z ∈ V)
      (hzDot : IsWBond W (axisColumnDot i z (h z)).1) :
      z + axisProjection i (A - D) ∈
        nbhd2 (cylAxisSupportLift (matchingPeriodHom N) i (e d).val.support) := by
    obtain ⟨c, w, hc, hw, hq⟩ := ((hm d).1 z).mp hz
    obtain ⟨l, hl⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hq
    change axisProjection i (matchingPeriodHom M l) = z - (w - axisProjection i A) at hl
    have halign : w - axisProjection i A + axisProjection i (matchingPeriodHom M l) = z := by
      rw [hl]
      abel
    have hperiod := lowerCollar_period M M P hP hM hM root i (t := 0) hg hp hzDot
      (hdot c hc.1 hc.2.1 w hw) (by simp) (by simp) l halign
    have hMN := periodMapStabilizer P hP M N hM hN root ⟨l, hperiod.1⟩
    refine ((hm d).2.1 _).mpr ⟨c, w, hc, hw, QuotientAddGroup.eq_iff_sub_mem.mpr ⟨l, ?_⟩⟩
    change axisProjection i (matchingPeriodHom N l) =
      z + axisProjection i (A - D) - (w - axisProjection i D)
    rw [← hMN, hl, map_sub]
    abel
  let z := axisPlanePoint i f.1.1
  let w := axisPlanePoint i (f.1.1 + TiltedIsing.unitVec f.1.2)
  have p := axisReferenceFootprint_faceToDot i ρ h hg V f hf
  have zDot : IsWBond W (axisColumnDot i z (h z)).1 :=
    facePath_in_lift_of_supported P root hsupport p hfW
  have wDot : IsWBond W (axisColumnDot i w (h w)).1 := by
    by_cases hj : i = f.1.2
    · have he : w = z := by
        dsimp [w, z]
        rw [← hj, ← axisColumnCube_eta i f.1.1, ← axisColumnCube_succ]
        simp only [axisColumnCube_plane]
      rw [he]
      exact zDot
    · have he : w = axisColumnNeighbor i f.1.2 z := by
        rw [← axisColumnCube_plane i (axisColumnNeighbor i f.1.2 z) (cubeCoord f.1.1 i),
          axisColumnCube_neighbor i f.1.2 hj]
        rw [show axisColumnCube i z (cubeCoord f.1.1 i) = f.1.1 from axisColumnCube_eta i _]
      have hwV : w ∈ V := hf.2.2
      rw [he] at hwV ⊢
      exact facePath_in_lift_of_supported P root hsupport
        (axisReferenceFootprint_neighborDots i f.1.2 hj ρ h hg V z hf.2.1 hwV) zDot
  refine ⟨hface f hfW hf.1, ?_, ?_⟩
  · change axisProjection i (f.1.1 + (A - D)) ∈ _
    rw [map_add]
    exact copySquare z hf.2.1 zDot
  · change axisProjection i (f.1.1 + (A - D) + TiltedIsing.unitVec f.1.2) ∈ _
    rw [add_right_comm f.1.1 (A - D), map_add]
    exact copySquare w hf.2.2 wDot

private theorem ownerFootprint_transfer {L : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L) (P : TorusPartialMatching L)
    (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N) (root : P.liftSupport)
    (i : Fin 3) {τ τ' σ ρ ρ' : Cube → Bool}
    {F : Finset (CylAxisDefect (matchingPeriodHom M) i τ)}
    {F' : Finset (CylAxisDefect (matchingPeriodHom N) i τ')}
    {e : ↥F ≃ ↥F'} {A D : Cube}
    (hm : AuxiliaryOwnerCollarMatch i e σ (P.liftComponent root) A D)
    (hm' : ownerCollarMembershipAgrees i e σ (P.liftComponent root) A D)
    {h : Square → ℤ} (hg : AxisHeightGraph i ρ h)
    (hp : CylPeriodic (matchingPeriodHom M) ρ)
    (ho : AntitoneIn i ρ') (hp' : CylPeriodic (matchingPeriodHom N) ρ')
    (hcopy : ∀ c, MeetsW (P.liftComponent root) c → ρ' (c + (A - D)) = ρ c)
    (hdot : ∀ c, IsWCube (P.liftComponent root) c → σ (c - A) ≠ τ (c - A) →
      ∀ w ∈ nbhd2 {axisPlanePoint i c},
        IsWBond (P.liftComponent root)
          (axisColumnDot i (w - axisProjection i A) (h (w - axisProjection i A))).1)
    (d : ↥F)
    (hsupport : ∀ f ∈ axisReferenceFootprint i ρ
        (nbhd2 (cylAxisSupportLift (matchingPeriodHom M) i d.val.support)),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftSupport)
    (hface : ∀ f : OrientedReferenceFace, IsWBond (P.liftComponent root) f.1 →
      f ∈ orientedReferenceFaces ρ →
      (interfaceTranslateBond (A - D) f.1, f.2) ∈ orientedReferenceFaces ρ')
    :
    (∀ f : OrientedReferenceFace, IsWBond (P.liftComponent root) f.1 →
      f ∈ axisReferenceFootprint i ρ (nbhd2 (cylAxisSupportLift (matchingPeriodHom M) i d.val.support)) →
      (interfaceTranslateBond (A - D) f.1, f.2) ∈ axisReferenceFootprint i ρ'
        (nbhd2 (cylAxisSupportLift (matchingPeriodHom N) i (e d).val.support))) ∧
    AuxiliaryOwnerFootprintPullback M N (P.liftComponent root) i A D ρ ρ'
      (nbhd2 (cylAxisSupportLift (matchingPeriodHom M) i d.val.support))
      (nbhd2 (cylAxisSupportLift (matchingPeriodHom N) i (e d).val.support))
      (fun c => IsWCube (P.liftComponent root) c ∧ σ (c - A) ≠ τ (c - A)) ∧
    (matchingPeriodHom M = matchingPeriodHom N →
      ∀ f : OrientedReferenceFace,
        f ∈ axisReferenceFootprint i ρ
          (nbhd2 (cylAxisSupportLift (matchingPeriodHom M) i d.val.support)) ↔
        (interfaceTranslateBond (A - D) f.1, f.2) ∈ axisReferenceFootprint i ρ'
          (nbhd2 (cylAxisSupportLift (matchingPeriodHom N) i (e d).val.support))) := by
  have hforward := ownerFootprint_forward M N P hP hM hN root i hm hg hp hdot d hsupport hface
  have hback := ownerFootprint_pullback M N P root hP hM hN i hm hm' hg ho hp' hcopy hdot d hsupport
  refine ⟨hforward, hback, ?_⟩
  intro he f
  constructor
  · intro hf
    obtain ⟨l, _, hl⟩ := supportedFace_lifts M P hP root f (hsupport f hf)
    let q : OrientedReferenceFace := (interfaceTranslateBond (matchingPeriodHom M l) f.1, f.2)
    have hq := axisFootprint_shift_mem i hp l d.val.support f hf
    have hs := hforward q hl hq
    have h := axisFootprint_shift_mem i hp' (-l) (e d).val.support
      (interfaceTranslateBond (A - D) q.1, q.2) hs
    simp only [q, map_neg, interfaceTranslateBond_add] at h
    have hl' := congrArg (fun G : L →+ Cube => G l) he
    rwa [hl', show matchingPeriodHom N l + (A - D) + -matchingPeriodHom N l = A - D
      by abel] at h
  · intro hf
    obtain ⟨l, q, _, hq, hshift⟩ := hback _ hf (Or.inl he)
    have h := axisFootprint_shift_mem i hp l d.val.support q hq
    have eq : (interfaceTranslateBond (matchingPeriodHom M l) q.1, q.2) = f := by
      rw [he]
      have hx := congrArg (fun r : OrientedReferenceFace =>
        (interfaceTranslateBond (-(A - D)) r.1, r.2)) hshift
      change (interfaceTranslateBond (-(A - D))
        (interfaceTranslateBond (A - D + matchingPeriodHom N l) q.1), q.2) =
        (interfaceTranslateBond (-(A - D)) (interfaceTranslateBond (A - D) f.1), f.2) at hx
      simpa only [interfaceTranslateBond_add, add_neg_cancel, interfaceTranslateBond_zero,
        show A - D + matchingPeriodHom N l + -(A - D) = matchingPeriodHom N l by abel] using hx
    rwa [eq] at h

private theorem ownerChange_forward {L : Type} [AddCommGroup L] {G G' : L →+ Cube}
    {i : Fin 3} {τ τ' σ σ' : Cube → Bool}
    {F : Finset (CylAxisDefect G i τ)} {F' : Finset (CylAxisDefect G' i τ')}
    {e : ↥F ≃ ↥F'} {W : Set HexVertex} {A D : Cube}
    (hF : CylAxisDefectFamilySeparated F) (hF' : CylAxisDefectFamilySeparated F')
    (hp : σ = combineCylAxisDefectFamily G i τ F hF)
    (hp' : σ' = combineCylAxisDefectFamily G' i τ' F' hF')
    (hm : AuxiliaryOwnerCollarMatch i e σ W A D)
    (hcopy : ∀ c, IsWCube W c → σ' (c - D) = σ (c - A) ∧ τ' (c - D) = τ (c - A))
    (d : ↥F) (c : Cube) (hc : IsWCube W c)
    (h : d.val.configuration (c - A) ≠ τ (c - A)) :
    (e d).val.configuration (c - D) ≠ τ' (c - D) := by
  have hcol : axisPlanePoint i (c - A) ∈ cylAxisSupportLift G i d.val.support := by
    rw [← d.val.supportLiftEq, axisDefectSupport_eq_changedCube_image]
    exact ⟨c - A, h, rfl⟩
  have hσ : σ (c - A) = d.val.configuration (c - A) :=
    (congrFun hp (c - A)).trans
      (combineCylAxisDefectFamily_eq_on_support F hF d.val d.property _ hcol)
  have hcol' : axisPlanePoint i (c - D) ∈ cylAxisSupportLift G' i (e d).val.support :=
    ((hm d).2.2 c hc (fun he => h (hσ.symm.trans he))).mp hcol
  have hσ' : σ' (c - D) = (e d).val.configuration (c - D) :=
    (congrFun hp' (c - D)).trans
      (combineCylAxisDefectFamily_eq_on_support F' hF' (e d).val (e d).property _ hcol')
  rw [← hσ', (hcopy c hc).1, hσ, (hcopy c hc).2]
  exact h

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- Every source owner face represented on the common lift remains in
its paired owner's full footprint after the diagonal shift. This includes
walls whose endpoint columns use different collar representatives, and
the new intermediate faces used to identify the inner owners' carriers.
The reverse readout covers every destination sorting dot, walls incident to
the one-square neighborhoods, walls whose endpoints admit a common
destination period, and walls without a distance-five pair of translated
collar centers. For equal periods the complete masks agree before taking the
quotient, after the root height shift (§3.1 [`sec:hmsos`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlock_copy_ownerFootprints
    (h₃M : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (B : AuxiliaryNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hWin : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (N : HoneycombTorusMatching Λ) (hTiles : auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let N' := N₀.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let t' := A - D
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let φ := auxiliaryReference S₀
    let shift (f : OrientedReferenceFace) : OrientedReferenceFace :=
      (interfaceTranslateBond t' f.1, f.2)
    let Transfers (i : Fin 3) (ρ ρ' σ τ : Cube → Bool)
        (V V' : Set Square) :=
      (∀ f : OrientedReferenceFace, IsWBond W f.1 →
        f ∈ axisReferenceFootprint i ρ V → shift f ∈ axisReferenceFootprint i ρ' V') ∧
      AuxiliaryOwnerFootprintPullback (S₀).planeMatching N' W i A D ρ ρ' V V'
        (fun c => IsWCube W c ∧ σ (c - A) ≠ τ (c - A)) ∧
      (matchingPeriodHom (S₀).planeMatching = matchingPeriodHom N' →
        ∀ f : OrientedReferenceFace,
          f ∈ axisReferenceFootprint i ρ V ↔ shift f ∈ axisReferenceFootprint i ρ' V')
    let Changes {i : Fin 3} {τ τ' : Cube → Bool}
        (d : CylAxisDefect (auxiliaryPeriodMap S₀) i τ)
        (d' : CylAxisDefect (auxiliaryPeriodMap N₀) i τ') :=
      ∀ c, IsWCube W c → d.configuration (c - A) ≠ τ (c - A) →
        d'.configuration (c - D) ≠ τ' (c - D)
    ∃ X : AuxiliaryInterfaceHistory N₀,
      AuxiliaryStageCopySupport N' W A D φ T X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I X.history.interface ∧
      X.history.excess = B.val.history.excess ∧
      (∀ f : OrientedReferenceFace, IsWBond W f.1 →
        (f ∈ orientedReferenceFaces φ ↔ shift f ∈ orientedReferenceFaces (auxiliaryReference N₀))) ∧
      (∃ e : ↥B.val.history.lower.outerDefects ≃ ↥X.history.lower.outerDefects,
        ∀ d, Transfers 0 φ (auxiliaryReference N₀) T φ
          (nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap S₀) 0 d.val.support))
          (nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap N₀) 0 (e d).val.support)) ∧
          (∀ f, IsWBond W f.1 → f ∈ cylAxisDefectAddedFaces d.val →
            shift f ∈ cylAxisDefectAddedFaces (e d).val) ∧ Changes d.val (e d).val) ∧
      (∃ e : ↥B.val.history.lower.innerDefects ≃ ↥X.history.lower.innerDefects,
        ∀ d, Transfers 1 T X.history.lower.intermediate S T
          (nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap S₀) 1 d.val.support))
          (nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap N₀) 1 (e d).val.support)) ∧
          Changes d.val (e d).val) ∧
      (∃ e : ↥B.val.history.verticalDefects ≃ ↥X.history.verticalDefects,
        ∀ d, Transfers 2 φ (auxiliaryReference N₀) I S
          (nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap S₀) 2 d.val.support))
          (nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap N₀) 2 (e d).val.support)) ∧
          Changes d.val (e d).val) := by
  intro N₀ N' a b A D W t' T S I φ shift Transfers Changes
  let M := (S₀).planeMatching
  have hW := auxiliaryGas_historyBlock_window_subset U s t g B hB P hWin
  obtain ⟨X, hcopy, hT, hS, hI, hEnergy, _, _, _, hfφ, hfT, _, _,
    ⟨e₀, hm₀, hm₀'⟩, ⟨e₁, hm₁, hm₁'⟩, ⟨e₂, hm₂, hm₂'⟩⟩ :=
    auxiliaryGas_historyBlock_copy_collarMembership U s h₃M t g B hB P hP root
      hM hWin N hTiles hN height
  have hA : diagProj A = 0 := by simp [A, diagProj]
  have liftCube (c : Cube) (hc : IsWCube W c) : IsWCube W (c - A) := by
    intro j
    rw [sub_eq_add_neg, hexTri_vertical _ _ (by simp [A, diagProj])]
    exact hc j
  have shiftCopy {ρ ρ' : Cube → Bool}
      (h : ∀ c, MeetsW W c → ρ' (c - D) = ρ (c - A)) :
      ∀ c, MeetsW W c → ρ' (c + (A - D)) = ρ c := by
    rintro c ⟨j, hj⟩
    have he := h (c + A) ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    rw [add_sub_cancel_right] at he
    simpa only [sub_eq_add_neg, add_assoc] using he
  have copyφ := shiftCopy (fun c hc =>
    (auxiliaryRootedReference_spin_eq_of_meets M N' P hM hN root height c hc).symm)
  have copyT := shiftCopy (fun c hc => (hcopy c hc).1)
  have copyFace {ρ ρ' : Cube → Bool}
      (ha : ∀ f : OrientedReferenceFace,
        (∃ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) →
        ((interfaceTranslateBond (-A) f.1, f.2) ∈ orientedReferenceFaces ρ ↔
          (interfaceTranslateBond (-D) f.1, f.2) ∈ orientedReferenceFaces ρ'))
      (f : OrientedReferenceFace) (hf : IsWBond W f.1) :
      f ∈ orientedReferenceFaces ρ ↔ shift f ∈ orientedReferenceFaces ρ' := by
    let f₀ : OrientedReferenceFace := (interfaceTranslateBond A f.1, f.2)
    have h₀ : IsWBond W f₀.1 := hf.vertical hA
    obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty f₀.1
    have hc := ha f₀ ⟨v, hv, h₀ v hv⟩
    rcases f with ⟨⟨c, j⟩, tag⟩
    simpa only [f₀, interfaceTranslateBond, shift, t', sub_eq_add_neg, add_assoc, add_neg_cancel,
      add_zero] using hc
  refine ⟨X, hT, hS, hI, hEnergy, copyFace hfφ, ⟨e₀, ?_⟩, ⟨e₁, ?_⟩, ⟨e₂, ?_⟩⟩
  · intro d
    refine ⟨?_, ?_, ?_⟩
    · have h₀ : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 0 ≠ 0 := by
        intro hz
        have hempty := B.val.lowerAdmissible.1 (fun h => h hz)
        exact Finset.notMem_empty _ (Eq.mp (congrArg (fun F => d.val ∈ F) hempty) d.property)
      let h (w : Square) := charge (axisDefectSupport.axisFiber 0 φ w)
      have hg := axisHeightGraph_of_antitone 0 φ
        (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S₀) 0)
        (auxiliaryReference_hasFiberEnds S₀ 0 h₀)
      refine ownerFootprint_transfer M N' P hP hM hN root 0 hm₀ hm₀' (h := h) hg
        (auxiliaryReference_periodic S₀)
        (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone N₀) 0)
        (auxiliaryReference_periodic N₀) copyφ ?_ d ?_ ?_
      · intro c hc hdiff z hz
        exact auxiliaryNormalizedBlock_outerCollar_in_lift U s B P root hW h₃M
          (liftCube c hc) hdiff _ (axisColumnDot_mem 0 φ h hg _ _
            ((axisCollar_sub_mem_iff 0 c A z).mpr hz))
      · intro f hf v hv
        exact hW (auxiliaryNormalizedBlock_lowerAssignedFace_in_window U s B (.inl d)
          f hf hf.1 hv)
      · exact fun f hf => (copyFace hfφ f hf).mp
    · intro f hfW hf
      let T' := X.history.lower.intermediate
      have hdiff : d.val.configuration f.1.1 ≠ φ f.1.1 ∨
          d.val.configuration (f.1.1 + TiltedIsing.unitVec f.1.2) ≠
            φ (f.1.1 + TiltedIsing.unitVec f.1.2) := by
        by_contra! he
        exact hf.2 ((orientedReferenceFaces_mem_congr d.val.configuration φ f he.1 he.2).mp hf.1)
      obtain ⟨hxW, hyW⟩ := meetsW_of_face (b := f.1) hfW
      have incident (c : Cube) (hc : MeetsW W c) (hd : d.val.configuration c ≠ φ c) :
          axisPlanePoint 0 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S₀) 0 d.val.support ∧
          axisPlanePoint 0 (c + t') ∈ cylAxisSupportLift (auxiliaryPeriodMap N₀) 0 (e₀ d).val.support := by
        have hcol : axisPlanePoint 0 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S₀) 0 d.val.support := by
          rw [← d.val.supportLiftEq, axisDefectSupport_eq_changedCube_image]
          exact ⟨c, hd, rfl⟩
        have hpatch : T c ≠ φ c := by
          have he := (congrFun B.val.history.lower.intermediateIsPatch c).trans
            (combineCylAxisDefectFamily_eq_on_support _ B.val.history.lower.outerSeparated
              d.val d.property c hcol)
          exact fun h => hd (he.symm.trans h)
        obtain ⟨j, hj⟩ := hc
        have hcW : IsWCube W c := hexTri_all_mem_of_one
          (Lift := P.liftSupport) (fun _ _ hv hw hr => liftComponent_closed P root hv hw hr) c
          (fun k => hW (auxiliaryNormalizedBlock_stageChange_in_window U s B T (Or.inl rfl)
            c hpatch (hexTri_mem_projection c k))) hj
        have hca : IsWCube W (c + A) := fun k => by rw [hexTri_vertical _ _ hA]; exact hcW k
        have hcA : c + A - A = c := add_sub_cancel_right _ _
        have hcD : c + A - D = c + t' := by dsimp [t']; abel
        have hmatch := ((hm₀ d).2.2 (c + A) hca (hcA.symm ▸ hpatch)).mp (hcA.symm ▸ hcol)
        change (QuotientAddGroup.mk (axisProjection 0 (c + A - D)) :
          CylAxisSquareTorus (auxiliaryPeriodMap N₀) 0) ∈ (e₀ d).val.support at hmatch
        rw [hcD] at hmatch
        exact ⟨hcol, hmatch⟩
      have sourceIncident : axisPlanePoint 0 f.1.1 ∈
          cylAxisSupportLift (auxiliaryPeriodMap S₀) 0 d.val.support ∨
          axisPlanePoint 0 (f.1.1 + TiltedIsing.unitVec f.1.2) ∈
            cylAxisSupportLift (auxiliaryPeriodMap S₀) 0 d.val.support :=
        hdiff.imp (fun h => (incident _ hxW h).1) (fun h => (incident _ hyW h).1)
      have destIncident : axisPlanePoint 0 (shift f).1.1 ∈
          cylAxisSupportLift (auxiliaryPeriodMap N₀) 0 (e₀ d).val.support ∨
          axisPlanePoint 0 ((shift f).1.1 + TiltedIsing.unitVec (shift f).1.2) ∈
            cylAxisSupportLift (auxiliaryPeriodMap N₀) 0 (e₀ d).val.support := by
        apply hdiff.imp (fun h => (incident _ hxW h).2)
        intro h
        change axisPlanePoint 0 (f.1.1 + t' + TiltedIsing.unitVec f.1.2) ∈ _
        rw [add_right_comm f.1.1 t']
        exact (incident _ hyW h).2
      have hs : f ∈ orientedReferenceFaces T := by
        change f ∈ orientedReferenceFaces B.val.history.lower.intermediate
        rw [B.val.history.lower.intermediateIsPatch]
        exact (combineCylAxisDefectFamily_face_congr _ B.val.history.lower.outerSeparated
          d.val d.property f sourceIncident).mpr hf.1
      have ht : shift f ∈ orientedReferenceFaces T' := (copyFace hfT f hfW).mp hs
      refine ⟨?_, fun hr => hf.2 ((copyFace hfφ f hfW).mpr hr)⟩
      exact (combineCylAxisDefectFamily_face_congr _ X.history.lower.outerSeparated
        (e₀ d).val (e₀ d).property (shift f) destIncident).mp
        (X.history.lower.intermediateIsPatch ▸ ht)
    · exact ownerChange_forward B.val.history.lower.outerSeparated X.history.lower.outerSeparated
        B.val.history.lower.intermediateIsPatch X.history.lower.intermediateIsPatch hm₀
        (fun c hc => ⟨(hcopy c ⟨0, hc 0⟩).1,
          (auxiliaryRootedReference_spin_eq_of_meets M N' P hM hN root height c ⟨0, hc 0⟩).symm⟩) d
  · intro d
    refine ⟨?_, ownerChange_forward B.val.history.lower.innerSeparated X.history.lower.innerSeparated
      B.val.history.lower.finalIsPatch X.history.lower.finalIsPatch hm₁
      (fun c hc => ⟨(hcopy c ⟨0, hc 0⟩).2.1, (hcopy c ⟨0, hc 0⟩).1⟩) d⟩
    have h₁ : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 1 ≠ 0 := by
      intro hz
      have hempty := B.val.lowerAdmissible.2.2.1 (fun h => h hz)
      exact Finset.notMem_empty _ (Eq.mp (congrArg (fun F => d.val ∈ F) hempty) d.property)
    let h (w : Square) := charge (axisDefectSupport.axisFiber 1 T w)
    have hg := axisHeightGraph_of_antitone 1 T
      (sosBudget_hmsos_antitone T B.val.history.lower.intermediateHmsos) (B.val.innerStep.2 h₁).2.1
    refine ownerFootprint_transfer M N' P hP hM hN root 1 hm₁ hm₁' (h := h) hg
      B.val.history.lower.intermediatePeriodic.1
      (sosBudget_hmsos_antitone _ X.history.lower.intermediateHmsos)
      X.history.lower.intermediatePeriodic.1 copyT ?_ d ?_ ?_
    · intro c hc hdiff z hz
      exact auxiliaryNormalizedBlock_innerCollar_in_lift U s B P root hW
        (liftCube c hc) hdiff _ (axisColumnDot_mem 1 T h hg _ _
          ((axisCollar_sub_mem_iff 1 c A z).mpr hz))
    · intro f hf v hv
      exact hW (auxiliaryNormalizedBlock_innerOwnerFace_in_window U s B d f hf hv)
    · exact fun f hf => (copyFace hfT f hf).mp
  · intro d
    refine ⟨?_, ownerChange_forward B.val.history.verticalSeparated X.history.verticalSeparated
      B.val.history.interfaceIsPatch X.history.interfaceIsPatch hm₂
      (fun c hc => ⟨(hcopy c ⟨0, hc 0⟩).2.2, (hcopy c ⟨0, hc 0⟩).2.1⟩) d⟩
    let h (w : Square) := charge (axisDefectSupport.axisFiber 2 φ w)
    have hg := axisHeightGraph_of_antitone 2 φ (auxiliaryReference_isMonotone S₀).2.2
      (auxiliaryReference_hasFiberEnds S₀ 2 h₃M.ne')
    refine ownerFootprint_transfer M N' P hP hM hN root 2 hm₂ hm₂' (h := h) hg
      (auxiliaryReference_periodic S₀) (auxiliaryReference_isMonotone N₀).2.2
      (auxiliaryReference_periodic N₀) copyφ ?_ d ?_ ?_
    · intro c hc hdiff z hz
      exact auxiliaryNormalizedBlock_thirdCollar_referenceDot_in_lift U s B P root hW h₃M
        (c - A) (liftCube c hc) hdiff _ ((axisCollar_sub_mem_iff 2 c A z).mpr hz)
    · intro f hf v hv
      exact hW (auxiliaryNormalizedBlock_oldFace_in_window U s B (.inr d) f hf.1
        ⟨f, hf, rfl⟩ hv)
    · exact fun f hf => (copyFace hfφ f hf).mp

end TiltedIsing.Impl.RG

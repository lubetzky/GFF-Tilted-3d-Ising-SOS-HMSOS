-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySupportCopy
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSorting
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns

/-! # Separation of copied third-stage components

A shared transverse collar column on the reconstructed graph forces the
two sheet indices to differ by a diagonal stabilizer period. This uses the
actual sorting dots, including those created by the earlier changes.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- If two translated third-stage collars share a column, the target
period comparing them is also the corresponding source period
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] ). -/
theorem auxiliaryLiftFirst_thirdCopy_collarPeriod
    {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
    {L : AddSubgroup HexCoord} (M N : PeriodicHoneycombMatching L)
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn M) (hN : P.ContainedIn N)
    (τ : Cube → Bool) (hτ : AntitoneIn 2 τ) (hp : CylPeriodic (matchingPeriodHom N) τ)
    (t : Cube)
    (hcopy : ∀ x, MeetsW (P.liftComponent root) x → τ (x + t) = X.history.lower.finalSurface x)
    {d e : ↥X.history.verticalDefects} {a b z w : Square}
    (hd : AuxiliaryLiftFirstThirdAnchored X (P.liftComponent root) d a)
    (he : AuxiliaryLiftFirstThirdAnchored X (P.liftComponent root) e b)
    (hz : z ∈ nbhd2 (cylLiftedSupportComponent (auxiliaryPeriodMap S) 2 d.val.support a))
    (hw : w ∈ nbhd2 (cylLiftedSupportComponent (auxiliaryPeriodMap S) 2 e.val.support b))
    (p : L) (hpz : w + axisProjection 2 (matchingPeriodHom N p) = z) :
    p ∈ P.componentStabilizer root ∧ matchingPeriodHom M p = matchingPeriodHom N p := by
  let R := X.history.lower.finalSurface
  let H (v : Square) := charge (axisDefectSupport.axisFiber 2 R v)
  have hg : AxisHeightGraph 2 R H := axisHeightGraph_of_antitone 2 R X.history.lower.finalSos
    (hasFiberEndsTwo_iff.mpr X.history.lower.finalPeriodic.2)
  have hzd := hd.1 _ (axisColumnDot_mem 2 R H hg _ z hz)
  have hwd := he.1 _ (axisColumnDot_mem 2 R H hg _ w hw)
  exact lowerCollar_period M N P hP hM hN root 2 hg hp hzd hwd
    (anchoredColumn_eq 2 z hg hτ hcopy hzd) (anchoredColumn_eq 2 w hg hτ hcopy hwd) p hpz

private theorem supportComponent_eq_of_link {E : Set Square} {a b x y : Square}
    (hx : x ∈ liftFirstSupportComponent E a) (hy : y ∈ liftFirstSupportComponent E b)
    (hxy : x = y ∨ SqStarAdj x y) :
    liftFirstSupportComponent E a = liftFirstSupportComponent E b := by
  let R (u v : Square) := u ∈ E ∧ v ∈ E ∧ SqStarAdj u v
  let : Std.Symm R := ⟨fun _ _ h => ⟨h.2.1, h.1, sqStarGraph.adj_symm h.2.2⟩⟩
  have hlink : Relation.ReflTransGen R x y := by
    rcases hxy with rfl | hxy
    · exact .refl
    · exact .single ⟨hx.1, hy.1, hxy⟩
  have hab : Relation.ReflTransGen R a b := hx.2.trans (hlink.trans (symm hy.2))
  ext w
  exact ⟨fun hw => ⟨hw.1, (symm hab).trans hw.2⟩, fun hw => ⟨hw.1, hab.trans hw.2⟩⟩

section Actual

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S
local notation "K" => cylLiftedSupportComponent G 2

/-- A copy of one lifted third-stage support on one target sheet. -/
def auxiliaryLiftFirstThirdSupportPiece (N : PeriodicHoneycombMatching L) (t : Cube)
    (d : ↥X.history.verticalDefects) (a : Square) (p : L) : Set Square :=
  {z | z - axisPlanePoint 2 (t + matchingPeriodHom N p) ∈ K d.val.support a}

/-- Two copied third-stage pieces that intersect or become star-adjacent
coincide. The sheet comparison uses the actual copied lower graph; on a
common sheet the equality or adjacency is already present on the source. -/
theorem auxiliaryLiftFirst_thirdSupportPieces_eq_of_link
    (N : PeriodicHoneycombMatching L) (P : TorusPartialMatching L)
    (hP : ((quotientHoneycomb L).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn S.planeMatching) (hN : P.ContainedIn N)
    (τ : Cube → Bool) (hτ : AntitoneIn 2 τ) (hp : CylPeriodic (matchingPeriodHom N) τ)
    (t : Cube)
    (hcopy : ∀ x, MeetsW (P.liftComponent root) x → τ (x + t) = X.history.lower.finalSurface x)
    {d e : ↥X.history.verticalDefects} {a b : Square} (p q : L)
    (hd : AuxiliaryLiftFirstThirdAnchored X (P.liftComponent root) d a)
    (he : AuxiliaryLiftFirstThirdAnchored X (P.liftComponent root) e b)
    {x y : Square}
    (hx : x ∈ auxiliaryLiftFirstThirdSupportPiece X N t d a p)
    (hy : y ∈ auxiliaryLiftFirstThirdSupportPiece X N t e b q)
    (hxy : x = y ∨ SqStarAdj x y) :
    auxiliaryLiftFirstThirdSupportPiece X N t d a p =
      auxiliaryLiftFirstThirdSupportPiece X N t e b q := by
  let Q := matchingPeriodHom N
  let v := axisPlanePoint 2 (t + Q p)
  let w := axisPlanePoint 2 (t + Q q)
  let δ := axisProjection 2 (Q (q - p))
  have hδ : w - v = δ := by
    change axisProjection 2 (t + Q q) - axisProjection 2 (t + Q p) =
      axisProjection 2 (Q (q - p))
    simp only [map_sub, map_add]
    abel
  have hlink : x - v = y - v ∨ SqStarAdj (x - v) (y - v) := by
    rcases hxy with h | h
    · exact Or.inl (congrArg (· - v) h)
    · exact Or.inr (by simpa only [sub_eq_add_neg] using sqStarAdj_translate h (-v))
  have hxK : x - v ∈ K d.val.support a := hx
  have hyK : y - w ∈ K e.val.support b := hy
  have hyv : y - v ∈ nbhd2 (K d.val.support a) := by
    refine mem_nbhd2_of_sqStarDist_le hxK ?_
    rcases hlink with heq | hadj
    · rw [heq]
      simp [sqStarDist_eq_supDist]
    · rw [sqStarDist_eq_supDist, (sqStarGraph.adj_symm hadj).2]
      decide
  have hyw : y - w ∈ nbhd2 (K e.val.support b) :=
    mem_nbhd2_of_sqStarDist_le hyK (by simp [sqStarDist_eq_supDist])
  have hcol : y - w + axisProjection 2 (Q (q - p)) = y - v := by
    change y - w + δ = y - v
    rw [← hδ]
    abel
  obtain ⟨_, hperiod⟩ := auxiliaryLiftFirst_thirdCopy_collarPeriod X S.planeMatching N P hP root
    hM hN τ hτ hp t hcopy hd he hyv hyw (q - p) hcol
  have hδ' : axisProjection 2 (G (q - p)) = δ :=
    congrArg (axisProjection 2) hperiod
  have htranslate := cylLiftedSupportComponent_translate G 2 (e.val.support : Set _) b (q - p)
  rw [hδ'] at htranslate
  have hyK' : y - v ∈ K e.val.support (b + δ) := by
    rw [htranslate]
    change y - v - δ ∈ K e.val.support b
    rw [← hδ, show y - v - (w - v) = y - w by abel]
    exact hyK
  have hde : d = e := by
    by_contra hn
    have hne : d.val ≠ e.val := fun h => hn (Subtype.ext h)
    apply X.history.verticalSeparated d.val d.property e.val e.property hne
      (QuotientAddGroup.mk (x - v)) hxK.1 (QuotientAddGroup.mk (y - v)) hyK'.1
    exact hlink.imp (congrArg QuotientAddGroup.mk) (fun h => ⟨_, _, rfl, rfl, h⟩)
  subst e
  have hK : K d.val.support a = K d.val.support (b + δ) :=
    supportComponent_eq_of_link hxK hyK' hlink
  ext z
  change z - v ∈ K d.val.support a ↔ z - w ∈ K d.val.support b
  rw [hK, htranslate]
  change z - v - δ ∈ K d.val.support b ↔ _
  rw [← hδ, show z - v - (w - v) = z - w by abel]

/-- The translated source piece is an entire star component of the recovered
target support. No adjacency introduced by the new period map can join it to
another piece (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_thirdCopy_component
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : PeriodicHoneycombMatching L) (hN : P.ContainedIn N)
    (a b : ℤ) (S' I' : Cube → Bool) (hS' : AntitoneIn 2 S')
    (hp : CylPeriodic (matchingPeriodHom N) S')
    (hcopy : ∀ x, MeetsW (P.liftComponent root) x →
      S' (x + ((a, a, a) - (b, b, b))) = X.history.lower.finalSurface x)
    (hchange : ∀ c, I' (c - (b, b, b)) ≠ S' (c - (b, b, b)) ↔
      ∃ p : L, let x := c - matchingPeriodHom N p
        IsWCube (P.liftComponent root) x ∧
          X.history.interface (x - (a, a, a)) ≠ X.history.lower.finalSurface (x - (a, a, a)))
    (d : ↥X.history.verticalDefects) (r : Square)
    (hr : r ∈ cylAxisSupportLift G 2 d.val.support)
    (hd : AuxiliaryLiftFirstThirdAnchored X (P.liftComponent root) d r) (p : L) :
    let t : Cube := (a, a, a) - (b, b, b)
    let q := r + axisPlanePoint 2 (t + matchingPeriodHom N p)
    liftFirstSupportComponent (axisDefectSupport 2 I' S') q =
      auxiliaryLiftFirstThirdSupportPiece X N t d r p := by
  intro t q
  let E := axisDefectSupport 2 I' S'
  let B := auxiliaryLiftFirstThirdSupportPiece X N t d r p
  let s := axisPlanePoint 2 (t + matchingPeriodHom N p)
  have cq : q = r + s := rfl
  have cover (z : Square) : z ∈ E ↔
      ∃ (e : ↥X.history.verticalDefects) (w : Square),
        w ∈ cylAxisSupportLift G 2 e.val.support ∧
        AuxiliaryLiftFirstThirdAnchored X (P.liftComponent root) e w ∧
        ∃ v : L, z ∈ auxiliaryLiftFirstThirdSupportPiece X N t e w v :=
    auxiliaryLiftFirst_thirdCopy_support X P root hW N a b S' I' hchange z
  have hB : B ⊆ E := fun z hz => (cover z).mpr ⟨d, r, hr, hd, p, hz⟩
  have hq : q ∈ B := by
    change q - s ∈ K d.val.support r
    rw [cq, add_sub_cancel_right]
    exact ⟨hr, .refl⟩
  have hclosed {u v : Square} (hu : u ∈ B) (hv : v ∈ E) (huv : SqStarAdj u v) : v ∈ B := by
    obtain ⟨e, w, _, he, f, hv'⟩ := (cover v).mp hv
    have heq := auxiliaryLiftFirst_thirdSupportPieces_eq_of_link X N P hP root hM hN
      S' hS' hp t hcopy p f hd he hu hv' (Or.inr huv)
    change v ∈ auxiliaryLiftFirstThirdSupportPiece X N t d r p
    rw [heq]
    exact hv'
  ext z
  constructor
  · intro hz
    obtain ⟨_, hpath⟩ := hz
    induction hpath with
    | refl => exact hq
    | tail _ hab ih => exact hclosed (ih hab.1) hab.2.1 hab.2.2
  · intro hz
    refine ⟨hB hz, ?_⟩
    have hz' : z - s ∈ K d.val.support r := hz
    have path (x : Square) (hx : Relation.ReflTransGen
        (fun u v => u ∈ cylAxisSupportLift G 2 (d.val.support : Set _) ∧
          v ∈ cylAxisSupportLift G 2 (d.val.support : Set _) ∧ SqStarAdj u v) r x) :
        Relation.ReflTransGen (fun u v => u ∈ E ∧ v ∈ E ∧ SqStarAdj u v) q (x + s) := by
      induction hx with
      | refl => rw [cq]
      | @tail u v hu huv ih =>
        have enters (y : Square) (hy : y ∈ K d.val.support r) : y + s ∈ E :=
          hB (show y + s - s ∈ K d.val.support r by rwa [add_sub_cancel_right])
        exact ih.tail ⟨enters u ⟨huv.1, hu⟩, enters v ⟨huv.2.1, hu.tail huv⟩,
          sqStarAdj_translate huv.2.2 s⟩
    simpa only [sub_add_cancel] using path (z - s) hz'.2

end Actual

end TiltedIsing.Impl.RG

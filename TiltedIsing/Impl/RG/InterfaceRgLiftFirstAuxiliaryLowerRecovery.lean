-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySeparation
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Sos.SmallLocalitySupport
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSorting
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns

/-! # Recovering the actual lower supports after the spin copy

See the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]. Both lower stages use the same transverse
component argument, with their own references and active-stage ends.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private structure SortingStage (S : InterfaceMatchingSector) (i : Fin 3) where
  ref : Cube → Bool
  configuration : Cube → Bool
  defects : Finset (CylAxisDefect (auxiliaryPeriodMap S) i ref)
  separated : CylAxisDefectFamilySeparated defects
  patch : configuration = combineCylAxisDefectFamily (auxiliaryPeriodMap S) i ref defects separated
  height : Square → ℤ
  graph : AxisHeightGraph i ref height

section Stage

variable {S : InterfaceMatchingSector} {i : Fin 3}

local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S
local notation "K" => cylLiftedSupportComponent G i

/-- The current-stage component of a supported root is assigned to this
diagonal lift by its actual sorting faces and its changed cubes. -/
private def StageAnchored (Y : SortingStage S i) (W : Set HexVertex)
    (d : ↥(SortingStage.defects Y)) (a : Square) : Prop :=
  (∀ f ∈ cylLiftFirstComponentFaces G i (SortingStage.ref Y) d.val.support a,
    ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) ∧
  (∀ c : Cube, axisPlanePoint i c ∈ cylLiftedSupportComponent G i d.val.support a →
    (SortingStage.configuration Y) c ≠ (SortingStage.ref Y) c → IsWCube W c)

private theorem liftComponent_eq_of_common {L₀ : AddSubgroup HexCoord} (P : TorusPartialMatching L₀)
    (r₁ r₂ : P.liftSupport) {v : HexVertex}
    (h₁ : v ∈ P.liftComponent r₁) (h₂ : v ∈ P.liftComponent r₂) :
    P.liftComponent r₁ = P.liftComponent r₂ := by
  have h := h₁.2.trans h₂.2.symm
  ext w
  exact ⟨fun hw => ⟨hw.1, h.symm.trans hw.2⟩, fun hw => ⟨hw.1, h.trans hw.2⟩⟩

/-- Membership in the copied stage support is exactly membership in
one of the translated source pieces over the chosen diagonal component.
Every piece is tracked before selecting target edges. -/
private theorem stageCopy_support (Y : SortingStage S i)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (root : P.liftSupport)
    (anchors : ∀ d : ↥(SortingStage.defects Y), ∀ a ∈ cylAxisSupportLift G i d.val.support,
      ∃ root' : P.liftSupport, StageAnchored Y (P.liftComponent root') d a)
    (N : PeriodicHoneycombMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (a b : ℤ) (S' I' : Cube → Bool)
    (hcopy : ∀ c, I' (c - (b, b, b)) ≠ S' (c - (b, b, b)) ↔
      ∃ p : diagonalLattice S.n S.Θ₁ S.Θ₂, let x := c - matchingPeriodHom N p
        IsWCube (P.liftComponent root) x ∧
          (SortingStage.configuration Y) (x - (a, a, a)) ≠ (SortingStage.ref Y) (x - (a, a, a)))
    (z : Square) :
    z ∈ axisDefectSupport i I' S' ↔
      ∃ (d : ↥(SortingStage.defects Y)) (r : Square),
        r ∈ cylAxisSupportLift G i d.val.support ∧
        StageAnchored Y (P.liftComponent root) d r ∧
        ∃ p : diagonalLattice S.n S.Θ₁ S.Θ₂,
          z - axisPlanePoint i ((a, a, a) - (b, b, b) + matchingPeriodHom N p) ∈
            cylLiftedSupportComponent G i d.val.support r := by
  let A : Cube := (a, a, a)
  let B : Cube := (b, b, b)
  let Q := matchingPeriodHom N
  have shift (c : Cube) (p : diagonalLattice S.n S.Θ₁ S.Θ₂) :
      axisPlanePoint i (c + A - B + Q p) - axisPlanePoint i (A - B + Q p) =
        axisPlanePoint i c := by
    rw [show c + A - B + Q p = c + (A - B + Q p) by abel,
      interfaceAxisPlanePoint_add, add_sub_cancel_right]
  have hA : diagProj A = 0 := by simp [A, diagProj]
  rw [axisDefectSupport_eq_changedCube_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : I' (y + B - B) ≠ S' (y + B - B) := by rwa [add_sub_cancel_right]
    obtain ⟨p, hp, hchange⟩ := (hcopy (y + B)).mp hy'
    let c := y + B - Q p - A
    have hc : IsWCube (P.liftComponent root) c := by
      intro j
      rw [← hexTri_vertical c A hA, show c + A = y + B - Q p from sub_add_cancel _ _]
      exact hp j
    have hpatch : combineCylAxisDefectFamily G i (SortingStage.ref Y)
        (SortingStage.defects Y) (SortingStage.separated Y) c ≠ (SortingStage.ref Y) c :=
      (SortingStage.patch Y) ▸ hchange
    obtain ⟨d, hd, hdc⟩ :=
      cyl_patch_changed_spin_support (SortingStage.defects Y) (SortingStage.separated Y) c hpatch
    let r := axisPlanePoint i c
    have hr : r ∈ cylLiftedSupportComponent G i d.support r := ⟨hdc, .refl⟩
    obtain ⟨root', hf, hx⟩ := anchors ⟨d, hd⟩ r hdc
    have he := liftComponent_eq_of_common P root' root (hx c hr hchange 0) (hc 0)
    refine ⟨⟨d, hd⟩, r, hdc, ⟨?_, ?_⟩, p, ?_⟩
    · simpa only [he] using hf
    · simpa only [he] using hx
    · have hyc : c + A - B + Q p = y := by dsimp [c]; abel
      rw [← hyc, shift]
      exact hr
  · rintro ⟨d, r, _, hd, p, hz⟩
    let x := z - axisPlanePoint i (A - B + Q p)
    have hx : x ∈ cylAxisSupportLift G i d.val.support := hz.1
    rw [← d.val.supportLiftEq, axisDefectSupport_eq_changedCube_image] at hx
    obtain ⟨c, hc, he⟩ := hx
    have hchange : (SortingStage.configuration Y) c ≠ (SortingStage.ref Y) c := by
      rw [(SortingStage.patch Y)]
      exact cyl_patch_changed_spin_of_member (SortingStage.defects Y)
        (SortingStage.separated Y) d.val d.property c hc
    have hcw := hd.2 c (he.symm ▸ hz) hchange
    let y := c + A - B + Q p
    have hy : y + B - Q p = c + A := by dsimp [y]; abel
    refine ⟨y, ?_, ?_⟩
    · have h : I' (y + B - B) ≠ S' (y + B - B) := (hcopy (y + B)).mpr ⟨p, by
        rw [hy]
        constructor
        · intro j
          simpa only [hexTri_vertical c A hA] using hcw j
        · rwa [add_sub_cancel_right]⟩
      rwa [add_sub_cancel_right] at h
    · have hh : axisPlanePoint i y - axisPlanePoint i (A - B + Q p) =
          z - axisPlanePoint i (A - B + Q p) := (shift c p).trans he
      simpa only [sub_add_cancel] using congrArg (fun w => w + axisPlanePoint i (A - B + Q p)) hh

/-- If two translated collars share a column, the target
period comparing them is also the corresponding source period
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] ). -/
private theorem stageCopy_collarPeriod (Y : SortingStage S i)
    {L₀ : AddSubgroup HexCoord} (M N : PeriodicHoneycombMatching L₀)
    (P : TorusPartialMatching L₀) (hP : ((quotientHoneycomb L₀).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn M) (hN : P.ContainedIn N)
    (τ : Cube → Bool) (hτ : AntitoneIn i τ) (hp : CylPeriodic (matchingPeriodHom N) τ)
    (t : Cube)
    (hcopy : ∀ x, MeetsW (P.liftComponent root) x → τ (x + t) = (SortingStage.ref Y) x)
    {d e : ↥(SortingStage.defects Y)} {a b z w : Square}
    (hd : StageAnchored Y (P.liftComponent root) d a)
    (he : StageAnchored Y (P.liftComponent root) e b)
    (hz : z ∈ nbhd2 (cylLiftedSupportComponent (auxiliaryPeriodMap S) i d.val.support a))
    (hw : w ∈ nbhd2 (cylLiftedSupportComponent (auxiliaryPeriodMap S) i e.val.support b))
    (p : L₀) (hpz : w + axisProjection i (matchingPeriodHom N p) = z) :
    p ∈ P.componentStabilizer root ∧ matchingPeriodHom M p = matchingPeriodHom N p := by
  let R := (SortingStage.ref Y)
  let H := (SortingStage.height Y)
  have hg : AxisHeightGraph i R H := (SortingStage.graph Y)
  have hzd := hd.1 _ (axisColumnDot_mem i R H hg _ z hz)
  have hwd := he.1 _ (axisColumnDot_mem i R H hg _ w hw)
  exact lowerCollar_period M N P hP hM hN root i hg hp hzd hwd
    (anchoredColumn_eq i z hg hτ hcopy hzd) (anchoredColumn_eq i w hg hτ hcopy hwd) p hpz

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

/-- A copy of one lifted stage support on one target sheet. -/
private def stagePiece (Y : SortingStage S i) (N : PeriodicHoneycombMatching L) (t : Cube)
    (d : ↥(SortingStage.defects Y)) (a : Square) (p : L) : Set Square :=
  {z | z - axisPlanePoint i (t + matchingPeriodHom N p) ∈ K d.val.support a}

/-- Two copied stage pieces that intersect or become star-adjacent
coincide. The sheet comparison uses the actual copied lower graph; on a
common sheet the equality or adjacency is already present on the source. -/
private theorem stagePieces_eq_of_link (Y : SortingStage S i)
    (N : PeriodicHoneycombMatching L) (P : TorusPartialMatching L)
    (hP : ((quotientHoneycomb L).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn S.planeMatching) (hN : P.ContainedIn N)
    (τ : Cube → Bool) (hτ : AntitoneIn i τ) (hp : CylPeriodic (matchingPeriodHom N) τ)
    (t : Cube)
    (hcopy : ∀ x, MeetsW (P.liftComponent root) x → τ (x + t) = (SortingStage.ref Y) x)
    {d e : ↥(SortingStage.defects Y)} {a b : Square} (p q : L)
    (hd : StageAnchored Y (P.liftComponent root) d a)
    (he : StageAnchored Y (P.liftComponent root) e b)
    {x y : Square}
    (hx : x ∈ stagePiece Y N t d a p)
    (hy : y ∈ stagePiece Y N t e b q)
    (hxy : x = y ∨ SqStarAdj x y) :
    stagePiece Y N t d a p =
      stagePiece Y N t e b q := by
  let Q := matchingPeriodHom N
  let v := axisPlanePoint i (t + Q p)
  let w := axisPlanePoint i (t + Q q)
  let δ := axisProjection i (Q (q - p))
  have hδ : w - v = δ := by
    change axisProjection i (t + Q q) - axisProjection i (t + Q p) =
      axisProjection i (Q (q - p))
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
  have hcol : y - w + axisProjection i (Q (q - p)) = y - v := by
    change y - w + δ = y - v
    rw [← hδ]
    abel
  obtain ⟨_, hperiod⟩ := stageCopy_collarPeriod Y S.planeMatching N P hP root
    hM hN τ hτ hp t hcopy hd he hyv hyw (q - p) hcol
  have hδ' : axisProjection i (G (q - p)) = δ :=
    congrArg (axisProjection i) hperiod
  have htranslate := cylLiftedSupportComponent_translate G i (e.val.support : Set _) b (q - p)
  rw [hδ'] at htranslate
  have hyK' : y - v ∈ K e.val.support (b + δ) := by
    rw [htranslate]
    change y - v - δ ∈ K e.val.support b
    rw [← hδ, show y - v - (w - v) = y - w by abel]
    exact hyK
  have hde : d = e := by
    by_contra hn
    have hne : d.val ≠ e.val := fun h => hn (Subtype.ext h)
    apply (SortingStage.separated Y) d.val d.property e.val e.property hne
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
private theorem stageCopy_component (Y : SortingStage S i)
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S.planeMatching)
    (anchors : ∀ d : ↥(SortingStage.defects Y), ∀ a ∈ cylAxisSupportLift G i d.val.support,
      ∃ root' : P.liftSupport, StageAnchored Y (P.liftComponent root') d a)
    (N : PeriodicHoneycombMatching L) (hN : P.ContainedIn N)
    (a b : ℤ) (S' I' : Cube → Bool) (hS' : AntitoneIn i S')
    (hp : CylPeriodic (matchingPeriodHom N) S')
    (hcopy : ∀ x, MeetsW (P.liftComponent root) x →
      S' (x + ((a, a, a) - (b, b, b))) = (SortingStage.ref Y) x)
    (hchange : ∀ c, I' (c - (b, b, b)) ≠ S' (c - (b, b, b)) ↔
      ∃ p : L, let x := c - matchingPeriodHom N p
        IsWCube (P.liftComponent root) x ∧
          (SortingStage.configuration Y) (x - (a, a, a)) ≠ (SortingStage.ref Y) (x - (a, a, a)))
    (d : ↥(SortingStage.defects Y)) (r : Square)
    (hr : r ∈ cylAxisSupportLift G i d.val.support)
    (hd : StageAnchored Y (P.liftComponent root) d r) (p : L) :
    let t : Cube := (a, a, a) - (b, b, b)
    let q := r + axisPlanePoint i (t + matchingPeriodHom N p)
    liftFirstSupportComponent (axisDefectSupport i I' S') q =
      stagePiece Y N t d r p := by
  intro t q
  let E := axisDefectSupport i I' S'
  let B := stagePiece Y N t d r p
  let s := axisPlanePoint i (t + matchingPeriodHom N p)
  have cq : q = r + s := rfl
  have cover (z : Square) : z ∈ E ↔
      ∃ (e : ↥(SortingStage.defects Y)) (w : Square),
        w ∈ cylAxisSupportLift G i e.val.support ∧
        StageAnchored Y (P.liftComponent root) e w ∧
        ∃ v : L, z ∈ stagePiece Y N t e w v :=
    stageCopy_support Y P root anchors N a b S' I' hchange z
  have hB : B ⊆ E := fun z hz => (cover z).mpr ⟨d, r, hr, hd, p, hz⟩
  have hq : q ∈ B := by
    change q - s ∈ K d.val.support r
    rw [cq, add_sub_cancel_right]
    exact ⟨hr, .refl⟩
  have hclosed {u v : Square} (hu : u ∈ B) (hv : v ∈ E) (huv : SqStarAdj u v) : v ∈ B := by
    obtain ⟨e, w, _, he, f, hv'⟩ := (cover v).mp hv
    have heq := stagePieces_eq_of_link Y N P hP root hM hN
      S' hS' hp t hcopy p f hd he hu hv' (Or.inr huv)
    change v ∈ stagePiece Y N t d r p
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
        (fun u v => u ∈ cylAxisSupportLift G i (d.val.support : Set _) ∧
          v ∈ cylAxisSupportLift G i (d.val.support : Set _) ∧ SqStarAdj u v) r x) :
        Relation.ReflTransGen (fun u v => u ∈ E ∧ v ∈ E ∧ SqStarAdj u v) q (x + s) := by
      induction hx with
      | refl => rw [cq]
      | @tail u v hu huv ih =>
        have enters (y : Square) (hy : y ∈ K d.val.support r) : y + s ∈ E :=
          hB (show y + s - s ∈ K d.val.support r by rwa [add_sub_cancel_right])
        exact ih.tail ⟨enters u ⟨huv.1, hu⟩, enters v ⟨huv.2.1, hu.tail huv⟩,
          sqStarAdj_translate huv.2.2 s⟩
    simpa only [sub_add_cancel] using path (z - s) hz'.2

end Stage

/-- The copied lower support is covered by translated source components, and
each piece is an entire recovered component with its exact mask on the actual
target reference. -/
def AuxiliaryLiftFirstStageGeometry {S : InterfaceMatchingSector} (i : Fin 3)
    (σ ρ : Cube → Bool) (F : Finset (CylAxisDefect (auxiliaryPeriodMap S) i ρ))
    (N : PeriodicHoneycombMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (W : Set HexVertex) (t : Cube) (σ' ρ' : Cube → Bool) : Prop :=
  let G := auxiliaryPeriodMap S
  let K (d : ↥F) (r : Square) := cylLiftedSupportComponent G i d.val.support r
  let faces (d : ↥F) (r : Square) := cylLiftFirstComponentFaces G i ρ d.val.support r
  let anchored (d : ↥F) (r : Square) :=
    (∀ f ∈ faces d r, ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) ∧
    (∀ c, axisPlanePoint i c ∈ K d r → σ c ≠ ρ c → IsWCube W c)
  let shift (p : diagonalLattice S.n S.Θ₁ S.Θ₂) := t + matchingPeriodHom N p
  (∀ z, z ∈ axisDefectSupport i σ' ρ' ↔
    ∃ (d : ↥F) (r : Square), r ∈ cylAxisSupportLift G i d.val.support ∧ anchored d r ∧
      ∃ p, z - axisPlanePoint i (shift p) ∈ K d r) ∧
  (∀ (d : ↥F) (r : Square), r ∈ cylAxisSupportLift G i d.val.support → anchored d r →
    ∀ p, let z := r + axisPlanePoint i (shift p)
      let K' := liftFirstSupportComponent (axisDefectSupport i σ' ρ') z
      K' = {x | x - axisPlanePoint i (shift p) ∈ K d r} ∧
        axisReferenceFootprint i ρ' (nbhd2 K') = orientedFaceShift (shift p) '' faces d r)

private theorem stageCopy_geometry
    {S : InterfaceMatchingSector} {i : Fin 3} (Y : SortingStage S i)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb (diagonalLattice S.n S.Θ₁ S.Θ₂)).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S.planeMatching)
    (anchors : ∀ d : ↥(SortingStage.defects Y), ∀ a ∈ cylAxisSupportLift (auxiliaryPeriodMap S) i d.val.support,
      ∃ root' : P.liftSupport, StageAnchored Y (P.liftComponent root') d a)
    (N : PeriodicHoneycombMatching (diagonalLattice S.n S.Θ₁ S.Θ₂)) (hN : P.ContainedIn N)
    (a b : ℤ) (σ' ρ' : Cube → Bool) (hρ' : AntitoneIn i ρ')
    (hp : CylPeriodic (matchingPeriodHom N) ρ')
    (hcopy : ∀ x, MeetsW (P.liftComponent root) x → ρ' (x + ((a, a, a) - (b, b, b))) = (SortingStage.ref Y) x)
    (hdiff : ∀ c, σ' (c - (b, b, b)) ≠ ρ' (c - (b, b, b)) ↔
      ∃ p : diagonalLattice S.n S.Θ₁ S.Θ₂, let x := c - matchingPeriodHom N p
        IsWCube (P.liftComponent root) x ∧ (SortingStage.configuration Y) (x - (a, a, a)) ≠ (SortingStage.ref Y) (x - (a, a, a))) :
    AuxiliaryLiftFirstStageGeometry i (SortingStage.configuration Y) (SortingStage.ref Y) (SortingStage.defects Y) N (P.liftComponent root)
      ((a, a, a) - (b, b, b)) σ' ρ' := by
  refine ⟨stageCopy_support Y P root anchors N a b ρ' σ' hdiff, ?_⟩
  intro d r hr hd p z K'
  let t : Cube := (a, a, a) - (b, b, b)
  let u := t + matchingPeriodHom N p
  have hK : K' = stagePiece Y N t d r p :=
    stageCopy_component Y P hP root hM anchors N hN a b ρ' σ' hρ' hp hcopy hdiff d r hr hd p
  refine ⟨hK, ?_⟩
  rw [hK]
  change axisReferenceFootprint i ρ'
    (nbhd2 {x | x - axisPlanePoint i u ∈ cylLiftedSupportComponent (auxiliaryPeriodMap S) i d.val.support r}) = _
  rw [nbhd2_translate]
  have hc (x : Cube) (hx : MeetsW (P.liftComponent root) x) : ρ' (x + u) = (SortingStage.ref Y) x := by
    change ρ' (x + (t + matchingPeriodHom N p)) = _
    rw [← add_assoc, hp, hcopy x hx]
  exact (liftFirstShiftedMask_eq_of_anchoredColumnDots i _ _ _ (SortingStage.graph Y) hρ' u _ hc hd.1).symm

section Actual

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂

private def outerStage (h₀ : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0) : SortingStage S 0 where
  ref := auxiliaryReference S
  configuration := X.history.lower.intermediate
  defects := X.history.lower.outerDefects
  separated := X.history.lower.outerSeparated
  patch := X.history.lower.intermediateIsPatch
  height z := charge (axisDefectSupport.axisFiber 0 (auxiliaryReference S) z)
  graph := axisHeightGraph_of_antitone 0 (auxiliaryReference S) (auxiliaryReference_isMonotone S).1
    (auxiliaryReference_hasFiberEnds S 0 h₀)

private def innerStage (h₁ : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0) : SortingStage S 1 where
  ref := X.history.lower.intermediate
  configuration := X.history.lower.finalSurface
  defects := X.history.lower.innerDefects
  separated := X.history.lower.innerSeparated
  patch := X.history.lower.finalIsPatch
  height z := charge (axisDefectSupport.axisFiber 1 X.history.lower.intermediate z)
  graph := axisHeightGraph_of_antitone 1 X.history.lower.intermediate
    (antitoneIn1_of_hmsosSurface X.history.lower.intermediateHmsos) (X.innerStep.2 h₁).2.1

/-- The same spin copy that produces the two intermediate graphs recovers
their active lower support components and wall masks. An inactive lower
stage gives an identity step (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_lowerStageCopy_geometry
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (h₃ : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (N : PeriodicHoneycombMatching L) (hN : P.ContainedIn N) (height : ℤ) :
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let t : Cube := (a, a, a) - (b, b, b)
    let W := P.liftComponent root
    let R := auxiliaryReference S
    let H := X.history.lower.intermediate
    let J := X.history.lower.finalSurface
    let R' := matchingSurface N
    ∃ H' J' : Cube → Bool,
      CylPeriodic (matchingPeriodHom N) H' ∧ CylPeriodic (matchingPeriodHom N) J' ∧
      AntitoneIn 1 H' ∧ AntitoneIn 2 H' ∧ AntitoneIn 2 J' ∧
      (∀ x, MeetsW W x → H' (x + t) = H x ∧ J' (x + t) = J x) ∧
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 →
        AuxiliaryLiftFirstStageGeometry 0 H R X.history.lower.outerDefects N W t H' R') ∧
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 →
        AuxiliaryLiftFirstStageGeometry 1 J H X.history.lower.innerDefects N W t J' H') ∧
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 = 0 → H' = R') ∧
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 = 0 → J' = H') := by
  intro a b t W R H J R'
  obtain ⟨H', J', _, hpH, hpJ, _, hH₁, hH₂, hJ₂, hcopy, hdH, _, _, hdJ, _⟩ :=
    auxiliaryLiftFirst_stagesCopy X P hP root hM hW N hN height
  let A : Cube := (a, a, a)
  let B : Cube := (b, b, b)
  have hA : diagProj A = 0 := by simp [A, diagProj]
  have copy (x : Cube) (hx : MeetsW W x) : H' (x + t) = H x ∧ J' (x + t) = J x := by
    have hx' : MeetsW W (x + A) := by
      obtain ⟨j, hj⟩ := hx
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have h := hcopy (x + A) hx'
    change H' (x + A - B) = H (x + A - A) ∧ J' (x + A - B) = J (x + A - A) ∧ _ at h
    rw [show x + A - A = x by abel, show x + A - B = x + t by change x + A - B = x + (A - B); abel] at h
    exact ⟨h.1, h.2.1⟩
  have refCopy (x : Cube) (hx : MeetsW W x) : R' (x + t) = R x := by
    have hx' : MeetsW W (x + A) := by
      obtain ⟨j, hj⟩ := hx
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have h := auxiliaryRootedReference_spin_eq_of_meets S.planeMatching N P hM hN root height
      (x + A) hx'
    change R (x + A - A) = R' (x + A - B) at h
    rw [show x + A - A = x by abel, show x + A - B = x + t by change x + A - B = x + (A - B); abel] at h
    exact h.symm
  refine ⟨H', J', hpH, hpJ, hH₁, hH₂, hJ₂, copy, ?_, ?_, ?_, ?_⟩
  · intro h₀
    exact stageCopy_geometry (outerStage X h₀) P hP root hM
      (fun d r hr => auxiliaryLiftFirst_outer_diagonalComponent X P hW h₃ d hr) N hN a b H' R'
      (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 (matchingSurface_monotone N)) 0)
      (matchingSurface_periodic N) refCopy hdH
  · intro h₁
    exact stageCopy_geometry (innerStage X h₁) P hP root hM
      (fun d r hr => auxiliaryLiftFirst_inner_diagonalComponent X P hW d hr) N hN a b J' H'
      hH₁ hpH (fun x hx => (copy x hx).1) hdJ
  · intro h
    funext x
    by_contra hn
    have hx : H' (x + B - B) ≠ R' (x + B - B) := by rwa [add_sub_cancel_right]
    obtain ⟨_, _, hs⟩ := (hdH (x + B)).mp hx
    exact hs (congrFun (X.outerStep.1 h) _)
  · intro h
    funext x
    by_contra hn
    have hx : J' (x + B - B) ≠ H' (x + B - B) := by rwa [add_sub_cancel_right]
    obtain ⟨_, _, hs⟩ := (hdJ (x + B)).mp hx
    exact hs (congrFun (X.innerStep.1 h) _)

/-- The exact periodized spin differences identify the lower-stage geometry
with the geometry of the assembled destination history (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_lowerStageCopy_geometry_with_support
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (h₃ : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (N : PeriodicHoneycombMatching L) (hN : P.ContainedIn N) (height : ℤ) :
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let A : Cube := (a, a, a)
    let B : Cube := (b, b, b)
    let t := A - B
    let W := P.liftComponent root
    let R := auxiliaryReference S
    let H := X.history.lower.intermediate
    let J := X.history.lower.finalSurface
    let R' := matchingSurface N
    ∃ H' J' : Cube → Bool,
      AuxiliaryStageCopySupport N W A B R H H' ∧
      AuxiliaryStageCopySupport N W A B R J J' ∧
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 →
        AuxiliaryLiftFirstStageGeometry 0 H R X.history.lower.outerDefects N W t H' R') ∧
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 →
        AuxiliaryLiftFirstStageGeometry 1 J H X.history.lower.innerDefects N W t J' H') := by
  intro a b A B t W R H J R'
  obtain ⟨H', J', _, hpH, _, _, hH₁, _, _, hcopy, hsH, hsJ, _, hdJ, _⟩ :=
    auxiliaryLiftFirst_stagesCopy X P hP root hM hW N hN height
  have hA : diagProj A = 0 := by simp [A, diagProj]
  have copy (x : Cube) (hx : MeetsW W x) : H' (x + t) = H x ∧ J' (x + t) = J x := by
    have hx' : MeetsW W (x + A) := by
      obtain ⟨j, hj⟩ := hx
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have h := hcopy (x + A) hx'
    change H' (x + A - B) = H (x + A - A) ∧ J' (x + A - B) = J (x + A - A) ∧ _ at h
    rw [show x + A - A = x by abel, show x + A - B = x + t by change x + A - B = x + (A - B); abel] at h
    exact ⟨h.1, h.2.1⟩
  have refCopy (x : Cube) (hx : MeetsW W x) : R' (x + t) = R x := by
    have hx' : MeetsW W (x + A) := by
      obtain ⟨j, hj⟩ := hx
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have h := auxiliaryRootedReference_spin_eq_of_meets S.planeMatching N P hM hN root height
      (x + A) hx'
    change R (x + A - A) = R' (x + A - B) at h
    rw [show x + A - A = x by abel, show x + A - B = x + t by change x + A - B = x + (A - B); abel] at h
    exact h.symm
  refine ⟨H', J', hsH, hsJ, ?_, ?_⟩
  · intro h₀
    exact stageCopy_geometry (outerStage X h₀) P hP root hM
      (fun d r hr => auxiliaryLiftFirst_outer_diagonalComponent X P hW h₃ d hr) N hN a b H' R'
      (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 (matchingSurface_monotone N)) 0)
      (matchingSurface_periodic N) refCopy hsH
  · intro h₁
    exact stageCopy_geometry (innerStage X h₁) P hP root hM
      (fun d r hr => auxiliaryLiftFirst_inner_diagonalComponent X P hW d hr) N hN a b J' H'
      hH₁ hpH (fun x hx => (copy x hx).1) hdJ

end Actual

end
end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockColumns
public import TiltedIsing.Impl.Interface.InterfaceCopyBubbleFree
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined
import TiltedIsing.Impl.Tetris.FirstExit

/-! # Same-sign paths to the vertical tails of a copied auxiliary block -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

private theorem near_column_of_starAdj {x y c : Cube} (h : TiltedIsing.StarAdj x y)
    (hc : squareOfCube x = squareOfCube c) : squareOfCube y ∈ nbhd2 {squareOfCube c} := by
  apply mem_nbhd2_of_sqStarDist_le (a := squareOfCube c) (by simp)
  rw [← hc, sqStarDist_eq_supDist]
  have h' : interfaceCubeStarGraph.Adj x y := h
  rcases starAdj_squareProjection (interfaceCubeStarGraph.adj_symm h') with he | he
  · simp [he]
  · rw [he.2]
    decide

private theorem tail_shift {J : Cube → Bool} {a t : Cube}
    (h : InterfaceColumnTail (fun c => J (c + t)) a) : InterfaceColumnTail J (a + t) := by
  change (J (a + t) = true → ∃ L, a.2.2 < L ∧
    ∀ z < L, J ((a.1, a.2.1, z) + t) = true) ∧
    (J (a + t) = false → ∃ R, R ≤ a.2.2 ∧
    ∀ z ≥ R, J ((a.1, a.2.1, z) + t) = false) at h
  constructor
  · intro hspin
    obtain ⟨L, hL, hh⟩ := h.1 hspin
    refine ⟨L + t.2.2, by change a.2.2 + t.2.2 < L + t.2.2; omega, fun z hz => ?_⟩
    have he : (((a + t).1, (a + t).2.1, z) : Cube) = (a.1, a.2.1, z - t.2.2) + t :=
      Prod.ext rfl (Prod.ext rfl (by change z = z - t.2.2 + t.2.2; omega))
    rw [he]
    exact hh _ (by omega)
  · intro hspin
    obtain ⟨R, hR, hh⟩ := h.2 hspin
    refine ⟨R + t.2.2, by change R + t.2.2 ≤ a.2.2 + t.2.2; omega, fun z hz => ?_⟩
    have he : (((a + t).1, (a + t).2.1, z) : Cube) = (a.1, a.2.1, z - t.2.2) + t :=
      Prod.ext rfl (Prod.ext rfl (by change z = z - t.2.2 + t.2.2; omega))
    rw [he]
    exact hh _ (by omega)

private theorem auxiliaryNormalizedBlock_signPath_of_collarAgreement
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (J : Cube → Bool) :
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    (∀ c, IsWCube (P.liftComponent root) c → I c ≠ S c →
      ∀ x, squareOfCube x ∈ nbhd2 {squareOfCube c} → J x = I x) →
    ∀ c x, IsWCube (P.liftComponent root) c → I c ≠ S c → squareOfCube x = squareOfCube c →
      ∃ e, Relation.ReflTransGen (fun u v => TiltedIsing.StarAdj u v ∧ J v = J x) x e ∧
        InterfaceColumnTail J e := by
  intro S I hcopy c x hc hci hx
  let D : Set Square := {q | ∃ y, IsWCube (P.liftComponent root) y ∧ I y ≠ S y ∧ squareOfCube y = q}
  let V : Set Square := {q | ∃ y, IsWCube (P.liftComponent root) y ∧ I y ≠ S y ∧
    q ∈ nbhd2 {squareOfCube y}}
  have hJ (y : Cube) (hy : squareOfCube y ∈ V) : I y = J y := by
    obtain ⟨z, hz, hzs, hzq⟩ := hy
    exact (hcopy z hz hzs y hzq).symm
  have dsub : D ⊆ V := by
    rintro q ⟨y, hy, hys, rfl⟩
    exact ⟨y, hy, hys, mem_nbhd2_of_sqStarDist_le (a := squareOfCube y)
      (by simp) (by simp [sqStarDist_eq_supDist])⟩
  have hxD : squareOfCube x ∈ D := ⟨c, hc, hci, hx.symm⟩
  have hExit (a b : Cube) (ha : squareOfCube a ∈ D) (_ : squareOfCube b ∉ D)
      (hab : TiltedIsing.StarAdj a b) : I b = J b ∧ squareOfCube b ∈ V := by
    obtain ⟨z, hz, hzs, hzq⟩ := ha
    have hb : squareOfCube b ∈ V := ⟨z, hz, hzs, near_column_of_starAdj hab hzq.symm⟩
    exact ⟨hJ b hb, hb⟩
  have hout (e : Cube) (heD : squareOfCube e ∉ D) (heV : squareOfCube e ∈ V) :
      InterfaceColumnTail J e := by
    obtain ⟨z, hz, hzs, hzq⟩ := heV
    have eq (k : ℤ) : J (e.1, e.2.1, k) = S (e.1, e.2.1, k) := by
      let y : Cube := (e.1, e.2.1, k)
      have hyi : I y = S y := by
        by_contra! hn
        exact heD ⟨y, auxiliaryNormalizedBlock_thirdCollar_change_in_lift U s B P hP root
          hM hW hz hzq hzs hn, hn, rfl⟩
      exact (hcopy z hz hzs y hzq).trans hyi
    apply interfaceColumnTail_of_antitone
    intro k
    rw [eq, eq]
    exact B.val.history.lower.finalSos (e.1, e.2.1, k)
  have hs : I x = J x := hJ x (dsub hxD)
  obtain ⟨b, hp, ht⟩ : ∃ b,
      Relation.ReflTransGen (fun u v => I u = I x ∧ I v = I x ∧ TiltedIsing.StarAdj u v) x b ∧
      (if I x then InOccupiedLowerTail I b else InVacantUpperTail I b) := by
    cases he : I x
    · obtain ⟨b, hp, ht⟩ := B.val.history.interfaceAdmissible.2.2.2 x he
      exact ⟨b, hp, by simpa only [he, Bool.false_eq_true, ite_false] using ht⟩
    · obtain ⟨b, hp, ht⟩ := B.val.history.interfaceAdmissible.2.2.1 x he
      exact ⟨b, hp, by simpa only [he, ite_true] using ht⟩
  have route := interfacePath_copy_or_exit I J (I x) D V hxD hp
    (fun y hy => hJ y (dsub hy)) hExit
  rw [hs] at route
  rcases route with ⟨hbD, hpath⟩ | ⟨e, heD, heV, _, hpath⟩
  · refine ⟨b, hpath, ?_⟩
    have hb (k : ℤ) : J (b.1, b.2.1, k) = I (b.1, b.2.1, k) := (hJ (b.1, b.2.1, k) (dsub hbD)).symm
    cases he : I x
    · exact (interfaceColumnTail_of_vacant I J b hb (by simpa [he] using ht)).2
    · exact (interfaceColumnTail_of_occupied I J b hb (by simpa [he] using ht)).2
  · exact ⟨e, hpath, hout e heD heV⟩

/-- The copied auxiliary interface satisfies both same-sign reachability tests.
On the copied support use the original path through the column collar. At
its first exterior cube the entire column is unchanged and antitone.
An original path staying inside the support retains its tail
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdStageCopy_reaches_tails
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N) (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let W := P.liftComponent root
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    ∃ S' I' : Cube → Bool,
      CylPeriodic (matchingPeriodHom N) S' ∧ CylPeriodic (matchingPeriodHom N) I' ∧
      AntitoneIn 2 S' ∧
      (∀ c, MeetsW W c → S' (c - (b, b, b)) = S (c - (a, a, a)) ∧
        I' (c - (b, b, b)) = I (c - (a, a, a))) ∧
      (∀ c, I' (c - (b, b, b)) ≠ S' (c - (b, b, b)) ↔
        ∃ d : Λ, let x := c - matchingPeriodHom N d
          IsWCube W x ∧ I (x - (a, a, a)) ≠ S (x - (a, a, a))) ∧
      AuxiliaryStageCopySupport N W (a, a, a) (b, b, b) (auxiliaryReference S₀) S S' ∧
      AuxiliaryStageCopySupport N W (a, a, a) (b, b, b) (auxiliaryReference S₀) I I' ∧
      (∀ x, ∃ e, Relation.ReflTransGen (fun u v => TiltedIsing.StarAdj u v ∧ I' v = I' x) x e ∧
        InterfaceColumnTail I' e) := by
  intro a b W S I
  obtain ⟨S', I', hS', hI', horder, hcopy, hchanges, hSdiff, hIdiff, _, hIcol⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy_collarColumns U s B P hP root hM hW N hN height
  refine ⟨S', I', hS', hI', horder, hcopy, hchanges, hSdiff, hIdiff, ?_⟩
  let A : Cube := (a, a, a)
  let D : Cube := (b, b, b)
  let G := matchingPeriodHom N
  have hA : diagProj A = 0 := by simp [A, diagProj]
  intro x
  by_cases hx : ∃ y, squareOfCube y = squareOfCube x ∧ I' y ≠ S' y
  · obtain ⟨y, hyx, hy⟩ := hx
    have hy' : I' (y + D - D) ≠ S' (y + D - D) := by rwa [add_sub_cancel_right]
    obtain ⟨d, hd, hchange⟩ := (hchanges (y + D)).mp hy'
    let c := y + D - G d - A
    let t := A - D + G d
    have hc' : c + A = y + D - G d := sub_add_cancel _ _
    have hc : IsWCube W c := by
      intro k
      rw [← hexTri_vertical c A hA, hc']
      exact hd k
    have hyc : c + t = y := by dsimp [c, t]; abel
    have hsquare : squareOfCube (x - t) = squareOfCube c := by
      change axisProjection 2 y = axisProjection 2 x at hyx
      change axisProjection 2 (x - t) = axisProjection 2 c
      rw [map_sub, ← hyx, ← hyc, map_add, add_sub_cancel_right]
    have col (z : Cube) (hz : IsWCube W z) (hzi : I z ≠ S z)
        (w : Cube) (hw : squareOfCube w ∈ nbhd2 {squareOfCube z}) :
        I' (w + t) = I w := by
      have hi := hI' d (w + (A - D))
      rw [add_assoc] at hi
      exact hi.trans (hIcol z hz hzi w hw)
    obtain ⟨e, hp, ht⟩ := auxiliaryNormalizedBlock_signPath_of_collarAgreement U s B P hP root
      hM hW (fun z => I' (z + t)) col c (x - t) hc hchange hsquare
    refine ⟨e + t, ?_, tail_shift ht⟩
    have hp' := Relation.ReflTransGen.lift
      (r := fun u v => TiltedIsing.StarAdj u v ∧ I' (v + t) = I' (x - t + t))
      (p := fun u v => TiltedIsing.StarAdj u v ∧ I' v = I' (x - t + t))
      (fun z => z + t) (fun u v huv => ⟨interface_starAdj_add u v t huv.1, huv.2⟩) _ _ hp
    simpa only [Function.onFun, sub_add_cancel] using hp'
  · refine ⟨x, .refl, interfaceColumnTail_of_antitone I' x ?_⟩
    have eq (k : ℤ) : I' (x.1, x.2.1, k) = S' (x.1, x.2.1, k) :=
      not_ne_iff.mp (fun h => hx ⟨(x.1, x.2.1, k), rfl, h⟩)
    intro k
    rw [eq, eq]
    exact horder (x.1, x.2.1, k)

end
end TiltedIsing.Impl.RG

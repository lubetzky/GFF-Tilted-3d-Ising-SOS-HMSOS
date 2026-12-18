-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarReverseSteps
import TiltedIsing.Impl.Interface.InterfaceCopyBubbleFree
import TiltedIsing.Impl.Tetris.QuotientInjectivity
import TiltedIsing.Impl.Sos.PlanarHistoryFootprints

/-! # First-exit admissibility for the reverse periodization -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S
local notation "ρ" => auxiliaryReference S

private theorem reverse_near_column_of_starAdj {x y : Cube} (h : TiltedIsing.StarAdj x y) :
    squareOfCube y ∈ nbhd2 {squareOfCube x} := by
  apply mem_nbhd2_of_sqStarDist_le (a := squareOfCube x) (by simp)
  rw [sqStarDist_eq_supDist]
  have h' : interfaceCubeStarGraph.Adj x y := h
  rcases starAdj_squareProjection (interfaceCubeStarGraph.adj_symm h') with he | he
  · simp [he]
  · rw [he.2]
    decide

private theorem reverse_signPath {I : Cube → Bool} {x e : Cube}
    (h : Relation.ReflTransGen (fun u v => TiltedIsing.StarAdj u v ∧ I v = I x) x e) :
    Relation.ReflTransGen (fun u v => I u = I x ∧ I v = I x ∧ TiltedIsing.StarAdj u v) x e ∧
      I e = I x := by
  induction h with
  | refl => exact ⟨.refl, rfl⟩
  | tail _ h ih => exact ⟨ih.1.tail ⟨ih.2, h.2, h.1⟩, h.2⟩

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The third-stage planar spin field over the embedded enlarged window
-- periodizes to an admissible cylindrical lift. The first exterior
-- column is unchanged and antitone, and an interior tail is read exactly.
theorem auxiliaryLiftFirst_planarHistory_periodized_admissible
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (hM : P.ContainedIn S.planeMatching) (root : P.liftSupport)
    (ht : P.componentStabilizer root = ⊥)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = ρ c)
    (hH : ∀ c, H.lower.intermediate.val c ≠ φ.spin c ∨
      H.lower.finalState.val c ≠ φ.spin c ∨ H.interface.val c ≠ φ.spin c →
      IsWCube (P.liftComponent root) c)
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
      P.liftComponent root) :
    let J := auxiliaryLiftFirstPeriodizeStage G ρ φ.spin ⟨H.interface.val, H.interface_relative_finite⟩
    CylInterface G J ∧ AdmissibleOneStep J := by
  intro J
  let F := auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.finalState
  let I := H.interface.val
  let K := H.lower.finalState.val
  let σ : SosFinitePlanarState φ.spin := ⟨I, H.interface_relative_finite⟩
  let W := P.liftComponent root
  let A : Set Square := {z | ∃ c, I c ≠ K c ∧ squareOfCube c = z}
  let V : Set Square := {z | ∃ c, I c ≠ K c ∧ z ∈ nbhd2 {squareOfCube c}}
  have hp : CylPeriodic G J := (auxiliaryLiftFirst_planarHistory_periodized_surfaces S h₃ H).2.2.1
  have hm : AntitoneIn 2 F := auxiliaryLiftFirst_periodizeStage_antitone P root ht
    H.lower.finalState hφ (fun c hc => hH c (Or.inr (Or.inl hc))) 2 H.lower.spinConstraints.2.2.2.2
  have sub : A ⊆ V := by
    rintro z ⟨c, hc, rfl⟩
    exact ⟨c, hc, mem_nbhd2_of_sqStarDist_le (a := squareOfCube c)
      (by simp) (by simp [sqStarDist_eq_supDist])⟩
  let L (z : Square) := charge (axisDefectSupport.axisFiber 2 K z)
  have hg : AxisHeightGraph 2 K L := axisHeightGraph_of_antitone 2 K H.lower.spinConstraints.2.2.2.2
    (planarHistory_state_ends _ 2 (φ.ends 2))
  have dots (z : Square) (hz : z ∈ V) :
      ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot 2 z (L z)).1, v ∈ W := by
    obtain ⟨c, hc, hz⟩ := hz
    exact auxiliaryLiftFirst_planarThirdCollar_in_expanded H hW
      (fun d hd => hH d (Or.inr (Or.inl hd))) hc
      (axisColumnDot_mem 2 K L hg _ z hz)
  have read (c : Cube) (hc : squareOfCube c ∈ V) : J c = I c ∧ F c = K c :=
    auxiliaryLiftFirst_periodizeStages_column_of_dot P hP hM root ht σ H.lower.finalState hφ
      (fun d hd => hH d (Or.inr (Or.inr hd))) (fun d hd => hH d (Or.inr (Or.inl hd))) 2 hg hm
      (fun d hd => dots (squareOfCube d) (sub ⟨d, hd, rfl⟩)) c (dots _ hc) c rfl
  have tail (e : Cube) (he : ∀ z : ℤ, J (e.1, e.2.1, z) = F (e.1, e.2.1, z)) :
      InterfaceColumnTail J e := by
    apply interfaceColumnTail_of_antitone
    intro k
    rw [he, he]
    exact hm (e.1, e.2.1, k)
  have reach (x : Cube) (hx : squareOfCube x ∈ A) :
      ∃ e, Relation.ReflTransGen (fun u v => TiltedIsing.StarAdj u v ∧ J v = J x) x e ∧
        InterfaceColumnTail J e := by
    obtain ⟨b, hb, htail⟩ : ∃ b,
        Relation.ReflTransGen (fun u v => I u = I x ∧ I v = I x ∧ TiltedIsing.StarAdj u v) x b ∧
          (if I x then InOccupiedLowerTail I b else InVacantUpperTail I b) := by
      cases he : I x
      · obtain ⟨b, hb, htail⟩ := H.admissible.2.2.1 x he
        exact ⟨b, hb, by simpa only [he, Bool.false_eq_true, ite_false] using htail⟩
      · obtain ⟨b, hb, htail⟩ := H.admissible.2.1 x he
        exact ⟨b, hb, by simpa only [he, ite_true] using htail⟩
    have copy := interfacePath_copy_or_exit I J (I x) A V hx hb
      (fun c hc => (read c (sub hc)).1.symm) (by
        intro c d hc _ hadj
        obtain ⟨z, hz, he⟩ := hc
        have hd : squareOfCube d ∈ V := ⟨z, hz, he ▸ reverse_near_column_of_starAdj hadj⟩
        exact ⟨(read d hd).1.symm, hd⟩)
    rw [← (read x (sub hx)).1] at copy
    rcases copy with ⟨hbA, path⟩ | ⟨e, heA, heV, _, path⟩
    · have line (z : ℤ) : J (b.1, b.2.1, z) = I (b.1, b.2.1, z) :=
        (read (b.1, b.2.1, z) (sub hbA)).1
      refine ⟨b, path, ?_⟩
      cases he : I x
      · exact (interfaceColumnTail_of_vacant I J b line (by simpa [he] using htail)).2
      · exact (interfaceColumnTail_of_occupied I J b line (by simpa [he] using htail)).2
    · refine ⟨e, path, tail e ?_⟩
      intro z
      have hr := read (e.1, e.2.1, z) heV
      exact hr.1.trans ((not_ne_iff.mp fun hc => heA ⟨(e.1, e.2.1, z), hc, rfl⟩).trans hr.2.symm)
  have all (x : Cube) :
      ∃ e, Relation.ReflTransGen (fun u v => TiltedIsing.StarAdj u v ∧ J v = J x) x e ∧
        InterfaceColumnTail J e := by
    by_cases hx : ∃ z : ℤ, J (x.1, x.2.1, z) ≠ F (x.1, x.2.1, z)
    · obtain ⟨z, hz⟩ := hx
      obtain ⟨p, hc⟩ := (auxiliaryLiftFirst_periodizeStages_diff_iff P root ht σ H.lower.finalState hφ
        (fun d hd => hH d (Or.inr (Or.inr hd))) (fun d hd => hH d (Or.inr (Or.inl hd))) _).mp hz
      let a := x - G p
      have hA : squareOfCube a ∈ A := ⟨(x.1, x.2.1, z) - G p, hc, rfl⟩
      obtain ⟨e, path, htail⟩ := reach a hA
      have ha : a + G p = x := sub_add_cancel _ _
      have hp' := interface_path_translate J (G p) (hp p) (J a) path
      rw [ha, ← hp p a, ha] at hp'
      exact ⟨e + G p, hp', interfaceColumnTail_translate J (G p) (hp p) e htail⟩
    · exact ⟨x, .refl, tail x (fun z => not_ne_iff.mp (fun h => hx ⟨z, h⟩))⟩
  have hn : PlaneNoBubble J := by
    refine ⟨(auxiliaryLiftFirst_planarHistory_periodized_surfaces S h₃ H).2.2.2, ?_, ?_⟩
    · intro x hx
      obtain ⟨e, he, htail⟩ := all x
      obtain ⟨path, he⟩ := reverse_signPath he
      rw [hx] at path he
      obtain ⟨L, hL, hcol⟩ := htail.1 he
      exact ⟨e, path, (e.1, e.2.1), L, rfl, rfl, hL, hcol⟩
    · intro x hx
      obtain ⟨e, he, htail⟩ := all x
      obtain ⟨path, he⟩ := reverse_signPath he
      rw [hx] at path he
      obtain ⟨R, hR, hcol⟩ := htail.2 he
      exact ⟨e, path, (e.1, e.2.1), R, rfl, rfl, hR, hcol⟩
  exact ⟨⟨hp, hn⟩, (admissibleOneStep_iff_planeNoBubble J).mpr
    ⟨hn, quotientPlaneNoBubble_surfaceConnected J hn⟩⟩

end
end TiltedIsing.Impl.RG

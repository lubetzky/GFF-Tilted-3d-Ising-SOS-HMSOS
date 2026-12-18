-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarWindowSupport
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSorting
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns
import TiltedIsing.Impl.Sos.PlanarHistoryFootprints

/-! # Recovering lifted support components from a periodized history -/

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

private theorem reverseStage_support_of_collars
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (hM : P.ContainedIn S.planeMatching) (root : P.liftSupport)
    (ht : P.componentStabilizer root = ⊥)
    {ψ : Cube → Bool} (σ τ : SosFinitePlanarState ψ)
    (hψ : ∀ c, MeetsW (P.liftComponent root) c → ψ c = ρ c)
    (hσ : ∀ c, σ.val c ≠ ψ c → IsWCube (P.liftComponent root) c)
    (hτ : ∀ c, τ.val c ≠ ψ c → IsWCube (P.liftComponent root) c)
    (i : Fin 3) (hτends : HasFiberEnds i τ.val) (hmono : AntitoneIn i τ.val)
    (collar : ∀ c, σ.val c ≠ τ.val c →
      ∀ f ∈ axisReferenceFootprint i τ.val (nbhd2 {axisPlanePoint i c}),
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root) :
    let E := axisDefectSupport i σ.val τ.val
    let q : Square → CylAxisSquareTorus G i := QuotientAddGroup.mk
    let A := auxiliaryLiftFirstPeriodizeStage G ρ ψ σ
    let B := auxiliaryLiftFirstPeriodizeStage G ρ ψ τ
    Set.InjOn q (nbhd2 E) ∧
      axisDefectSupport i A B = cylAxisSupportLift G i (q '' E) ∧
      ∀ r ∈ E, cylLiftedSupportComponent G i (q '' E) r = liftFirstSupportComponent E r ∧
        axisReferenceFootprint i B (nbhd2 (cylLiftedSupportComponent G i (q '' E) r)) =
          axisReferenceFootprint i τ.val (nbhd2 (liftFirstSupportComponent E r)) := by
  intro E q A B
  let H (z : Square) := charge (axisDefectSupport.axisFiber i τ.val z)
  have hg : AxisHeightGraph i τ.val H := axisHeightGraph_of_antitone i τ.val hmono hτends
  have hm : AntitoneIn i B := auxiliaryLiftFirst_periodizeStage_antitone P root ht τ hψ hτ i hmono
  have hp : CylPeriodic G B :=
    auxiliaryLiftFirst_periodizeStage_periodic_of_periodic G (auxiliaryReference_periodic S) τ
  have dots (z : Square) (hz : z ∈ nbhd2 E) :
      ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot i z (H z)).1, v ∈ P.liftComponent root := by
    obtain ⟨a, ha, hza⟩ := mem_nbhd2_exists hz
    have he : a ∈ axisDefectSupport i σ.val τ.val := ha
    rw [axisDefectSupport_eq_changedCube_image] at he
    obtain ⟨c, hc, rfl⟩ := he
    exact collar c hc _ (axisColumnDot_mem i τ.val H hg _ z
      (mem_nbhd2_of_sqStarDist_le (by simp) hza))
  have read (z : Square) (hz : z ∈ nbhd2 E) (k : ℤ) :
      B (axisColumnCube i z k + 0) = τ.val (axisColumnCube i z k) :=
    anchoredColumn_eq i z hg hm
      (fun c hc => by simpa only [add_zero] using
        auxiliaryLiftFirst_periodizeStage_trace_of_sheet P root ht τ hψ hτ c hc)
      (dots z hz) k
  have inj : Set.InjOn q (nbhd2 E) := by
    intro x hx y hy hxy
    obtain ⟨p, hp'⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hxy
    change axisProjection i (G p) = x - y at hp'
    have he : y + axisProjection i (G p) = x := by rw [hp']; abel
    have hs := (lowerCollar_period S.planeMatching S.planeMatching P hP hM hM root i hg hp
      (dots x hx) (dots y hy) (read x hx) (read y hy) p he).1
    rw [ht, AddSubgroup.mem_bot] at hs
    simpa only [hs, map_zero, add_zero] using he.symm
  have sub : E ⊆ nbhd2 E := fun _ hx => mem_nbhd2_of_sqStarDist_le hx (by simp [sqStarDist_eq_supDist])
  have liftSupport : E ⊆ cylAxisSupportLift G i (q '' E) := fun _ hx => Set.mem_image_of_mem q hx
  refine ⟨inj, ?_, ?_⟩
  · rw [axisDefectSupport_eq_changedCube_image]
    ext z
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨p, hd⟩ := (auxiliaryLiftFirst_periodizeStages_diff_iff P root ht σ τ hψ hσ hτ c).mp hc
      have he : axisPlanePoint i (c - G p) ∈ E := axisDefectSupport_of_spin_ne i _ _ _ hd
      refine ⟨_, he, QuotientAddGroup.eq_iff_sub_mem.mpr ⟨-p, ?_⟩⟩
      change axisProjection i (G (-p)) = axisProjection i (c - G p) - axisProjection i c
      rw [map_sub, map_neg, map_neg]
      abel
    · rintro ⟨z', hz', hq⟩
      have hz'' : z' ∈ axisDefectSupport i σ.val τ.val := hz'
      rw [axisDefectSupport_eq_changedCube_image] at hz''
      obtain ⟨c, hc, rfl⟩ := hz''
      obtain ⟨p, hp'⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hq.symm
      change axisProjection i (G p) = z - axisProjection i c at hp'
      refine ⟨c + G p, (auxiliaryLiftFirst_periodizeStages_diff_iff P root ht σ τ hψ hσ hτ _).mpr
        ⟨p, by rwa [add_sub_cancel_right]⟩, ?_⟩
      change axisProjection i (c + G p) = z
      rw [map_add, hp']
      abel
  · intro r hr
    have component :
        cylLiftedSupportComponent G i (q '' E) r = liftFirstSupportComponent E r := by
      ext z
      constructor
      · intro hz
        have path := hz.2
        have reach : ∀ {z}, Relation.ReflTransGen
            (fun x y => x ∈ cylAxisSupportLift G i (q '' E) ∧
              y ∈ cylAxisSupportLift G i (q '' E) ∧ SqStarAdj x y) r z →
            z ∈ liftFirstSupportComponent E r := by
          intro z path
          induction path with
          | refl => exact ⟨hr, .refl⟩
          | @tail x z _ hstep ih =>
            have hz' : z ∈ nbhd2 E := by
              apply mem_nbhd2_of_sqStarDist_le ih.1
              rw [sqStarDist_eq_supDist, (sqStarGraph.adj_symm hstep.2.2).2]
              decide
            obtain ⟨y, hy, hq⟩ := hstep.2.1
            have he : y = z := inj (sub hy) hz' hq
            have hzE : z ∈ E := he ▸ hy
            exact ⟨hzE, ih.2.tail ⟨ih.1, hzE, hstep.2.2⟩⟩
        exact reach path
      · intro h
        exact ⟨liftSupport h.1, Relation.ReflTransGen.mono
          (fun _ _ he => ⟨liftSupport he.1, liftSupport he.2.1, he.2.2⟩) r z h.2⟩
    refine ⟨component, ?_⟩
    rw [component]
    ext f
    constructor <;> rintro ⟨⟨hface, hor⟩, hl, hu⟩ <;> refine ⟨⟨?_, ?_⟩, hl, hu⟩
    all_goals
      have fit (z : Cube) (hz : axisPlanePoint i z ∈ nbhd2 (liftFirstSupportComponent E r)) :
          B z = τ.val z := by
        have hz' : axisProjection i z ∈ nbhd2 E := nbhd2_mono_of_subset (fun _ h => h.1) hz
        have h := read (axisProjection i z) hz' (cubeCoord z i)
        have he : axisColumnCube i (axisProjection i z) (cubeCoord z i) = z := by
          fin_cases i <;> rcases z with ⟨x, y, z⟩ <;> rfl
        rwa [add_zero, he] at h
      have hleft := fit _ hl
      have hright := fit _ hu
      first
      | exact fun he => hface (hleft.trans (he.trans hright.symm))
      | exact hleft.symm.trans hor
      | exact fun he => hface (hleft.symm.trans (he.trans hright))
      | exact hleft.trans hor

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- For each actual planar sorting step the transverse projection is
-- injective on the whole collar. The actual periodized changed columns
-- are the lift of the projected support. Their rooted lifted components
-- are exactly the corresponding planar star components.
theorem auxiliaryLiftFirst_planarHistory_periodized_supports
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (hM : P.ContainedIn S.planeMatching) (root : P.liftSupport)
    (ht : P.componentStabilizer root = ⊥)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = ρ c)
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
      P.liftComponent root) :
    let O : SosFinitePlanarState φ.spin := ⟨φ.spin, by simp⟩
    let V : SosFinitePlanarState φ.spin := ⟨H.interface.val, H.interface_relative_finite⟩
    let E (i : Fin 3) (σ τ : SosFinitePlanarState φ.spin) :=
      axisDefectSupport i σ.val τ.val
    let per := auxiliaryLiftFirstPeriodizeStage G ρ φ.spin
    let ok (i : Fin 3) (σ τ : SosFinitePlanarState φ.spin) :=
      let q : Square → CylAxisSquareTorus G i := QuotientAddGroup.mk
      Set.InjOn q (nbhd2 (E i σ τ)) ∧
        axisDefectSupport i (per σ) (per τ) = cylAxisSupportLift G i (q '' E i σ τ) ∧
        ∀ r ∈ E i σ τ, cylLiftedSupportComponent G i (q '' E i σ τ) r = liftFirstSupportComponent (E i σ τ) r ∧
          axisReferenceFootprint i (per τ) (nbhd2 (cylLiftedSupportComponent G i (q '' E i σ τ) r)) =
            axisReferenceFootprint i τ.val (nbhd2 (liftFirstSupportComponent (E i σ τ) r))
    ok 0 H.lower.intermediate O ∧ ok 1 H.lower.finalState H.lower.intermediate ∧ ok 2 V H.lower.finalState := by
  intro O V E per ok
  have hH := auxiliaryLiftFirst_planarHistory_changes_in_expanded H hW
  have sT (c : Cube) (hc : H.lower.intermediate.val c ≠ φ.spin c) := hH c (Or.inl hc)
  have sF (c : Cube) (hc : H.lower.finalState.val c ≠ φ.spin c) := hH c (Or.inr (Or.inl hc))
  have sI (c : Cube) (hc : V.val c ≠ φ.spin c) := hH c (Or.inr (Or.inr hc))
  refine ⟨reverseStage_support_of_collars P hP hM root ht H.lower.intermediate O hφ sT
    (fun _ hc => (hc rfl).elim) 0 (φ.ends 0)
    (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 φ.monotone) 0)
    (fun _ hc _ hf => auxiliaryLiftFirst_planarOuterCollar_in_expanded H hW hc hf), ?_, ?_⟩
  · exact reverseStage_support_of_collars P hP hM root ht H.lower.finalState H.lower.intermediate
      hφ sF sT 1 (planarHistory_state_ends _ 1 (φ.ends 1)) H.lower.spinConstraints.2.2.1
      (fun _ hc _ hf => auxiliaryLiftFirst_planarInnerCollar_in_expanded H hW sT hc hf)
  · exact reverseStage_support_of_collars P hP hM root ht V H.lower.finalState
      hφ sI sF 2 (planarHistory_state_ends _ 2 (φ.ends 2)) H.lower.spinConstraints.2.2.2.2
      (fun _ hc _ hf => auxiliaryLiftFirst_planarThirdCollar_in_expanded H hW sF hc hf)

end
end TiltedIsing.Impl.RG

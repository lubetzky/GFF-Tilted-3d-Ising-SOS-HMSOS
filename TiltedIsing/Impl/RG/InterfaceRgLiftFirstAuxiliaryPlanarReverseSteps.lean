-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPeriodizedSorting
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarSortingDots
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockEnds
import TiltedIsing.Impl.Sos.PlanarHistoryFootprints

/-! # Actual reverse sorting steps of the lift-first interface history -/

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

private theorem periodized_empty (ψ : Cube → Bool) :
    auxiliaryLiftFirstPeriodizeStage G ρ ψ ⟨ψ, by simp⟩ = ρ := by
  funext c
  simp [auxiliaryLiftFirstPeriodizeStage]

private theorem inactive_periodizedReference (i : Fin 3)
    (hi : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i = 0)
    {B : Cube → Bool} (hp : CylPeriodic G B) (ha : AntitoneIn i B) :
    Function.Periodic B (TiltedIsing.unitVec i) := by
  apply inactiveSector_intermediate_constant S.n S.Θ₁ S.Θ₂ S.matching i hi
  · intro c hc
    have he : stepCube (c - TiltedIsing.unitVec i) i = c := by
      fin_cases i <;> simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.sub_def]
    have h := ha (c - TiltedIsing.unitVec i)
    rw [he, hc] at h
    cases hs : B (c - TiltedIsing.unitVec i)
    · rw [hs] at h
      exact h rfl
    · rfl
  · intro v hv
    rw [← InterfaceMatchingSector.planeMatching_eq_positiveLift S] at hv
    obtain ⟨d, rfl⟩ := hv
    exact hp d

private theorem periodizedStep_of_collars
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (hM : P.ContainedIn S.planeMatching) (root : P.liftSupport)
    (ht : P.componentStabilizer root = ⊥)
    {ψ : Cube → Bool} (σ τ : SosFinitePlanarState ψ)
    (hψ : ∀ c, MeetsW (P.liftComponent root) c → ψ c = ρ c)
    (hσ : ∀ c, σ.val c ≠ ψ c → IsWCube (P.liftComponent root) c)
    (hτ : ∀ c, τ.val c ≠ ψ c → IsWCube (P.liftComponent root) c)
    (i : Fin 3) (hσends : HasFiberEnds i σ.val) (hτends : HasFiberEnds i τ.val)
    (hmono : AntitoneIn i τ.val) (hsort : tetris i σ.val = τ.val)
    (hB : CylSurface G (auxiliaryLiftFirstPeriodizeStage G ρ ψ τ))
    (collar : ∀ c, σ.val c ≠ τ.val c →
      ∀ f ∈ axisReferenceFootprint i τ.val (nbhd2 {axisPlanePoint i c}),
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root) :
    let A := auxiliaryLiftFirstPeriodizeStage G ρ ψ σ
    let B := auxiliaryLiftFirstPeriodizeStage G ρ ψ τ
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i = 0 → A = B) ∧
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i ≠ 0 → tetris i A = B) := by
  intro A B
  let H (z : Square) := charge (axisDefectSupport.axisFiber i τ.val z)
  have hg : AxisHeightGraph i τ.val H := axisHeightGraph_of_antitone i τ.val hmono hτends
  have hm : AntitoneIn i B := auxiliaryLiftFirst_periodizeStage_antitone P root ht τ hψ hτ i hmono
  have dots (x : Cube) (hx : σ.val x ≠ τ.val x) :
      ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot i (axisProjection i x) (H (axisProjection i x))).1,
        v ∈ P.liftComponent root := by
    apply collar x hx
    apply axisColumnDot_mem i τ.val H hg
    change axisPlanePoint i x ∈ nbhd2 {axisPlanePoint i x}
    exact mem_nbhd2_of_sqStarDist_le (a := axisPlanePoint i x) (by simp) (by simp [sqStarDist_eq_supDist])
  have cols (x : Cube) (hx : σ.val x ≠ τ.val x) :=
    auxiliaryLiftFirst_periodizeStages_column_of_dot P hP hM root ht σ τ hψ hσ hτ i hg hm dots x (dots x hx)
  constructor
  · intro hi
    funext c
    by_contra hc
    obtain ⟨p, hp⟩ := (auxiliaryLiftFirst_periodizeStages_diff_iff P root ht σ τ hψ hσ hτ c).mp hc
    let x := c - G p
    let z := axisProjection i x
    let y := axisColumnCube i z (H z - 1)
    have hz (k : ℤ) : axisProjection i (axisColumnCube i z k) = axisProjection i x :=
      axisColumnCube_plane _ _ _
    have hy (k : ℤ) : B (axisColumnCube i z k) = decide (k < H z) :=
      ((cols x hp) _ (hz k)).2.trans (hg z k)
    have step : y + TiltedIsing.unitVec i = axisColumnCube i z (H z) := by
      rw [← axisColumnCube_succ]
      congr 1
      omega
    have h := inactive_periodizedReference i hi hB.1 hm y
    change B (y + TiltedIsing.unitVec i) = B y at h
    rw [step, hy, show y = axisColumnCube i z (H z - 1) from rfl, hy] at h
    simp at h
  · intro hi
    funext c
    by_cases hc : ∃ y, axisProjection i y = axisProjection i c ∧ A y ≠ B y
    · obtain ⟨y, hy, hd⟩ := hc
      obtain ⟨p, hp⟩ := (auxiliaryLiftFirst_periodizeStages_diff_iff P root ht σ τ hψ hσ hτ y).mp hd
      let g := G p
      have transport (z : Cube) (hz : axisProjection i z = axisProjection i c) :
          A z = σ.val (z - g) ∧ B z = τ.val (z - g) := by
        have hz' : axisProjection i (z - g) = axisProjection i (y - G p) := by
          rw [map_sub, map_sub, hz, hy]
        have h := cols (y - G p) hp _ hz'
        have he : z - g + G p = z := sub_add_cancel _ _
        have ha := auxiliaryLiftFirst_periodizeStage_periodic_of_periodic G (auxiliaryReference_periodic S) σ p (z - g)
        have hb := hB.1 p (z - g)
        rw [he] at ha hb
        exact ⟨ha.trans h.1, hb.trans h.2⟩
      have hf : fiber i A c = fiber i (fun z => σ.val (z + -g)) c := by
        funext k
        have hz : axisProjection i (setCubeCoord c i k) = axisProjection i c := by fin_cases i <;> rfl
        simpa only [fiber, sub_eq_add_neg] using (transport _ hz).1
      change sorted (fiber i A c) (cubeCoord c i) = B c
      rw [hf]
      change tetris i (fun z => σ.val (z + -g)) c = B c
      rw [tetris_translate i σ.val hσends, hsort, ← sub_eq_add_neg, (transport c rfl).2]
    · have hf : fiber i A c = fiber i B c := by
        funext k
        by_contra hn
        exact hc ⟨setCubeCoord c i k, by fin_cases i <;> rfl, hn⟩
      change sorted (fiber i A c) (cubeCoord c i) = B c
      rw [hf]
      exact congrFun (tetris_eq_self_of_antitone i B
        (auxiliarySector_hasFiberEnds_of_cylSurface S h₃ hB i hi) hm) c

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- An actual finite planar history lying over an embedded enlarged window
-- periodizes to the correct inverse sorting steps in all three directions.
-- A frozen lower direction gives the identity prescribed for the cylinder.
theorem auxiliaryLiftFirst_planarHistory_periodized_sorting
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
    let T := auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.intermediate
    let F := auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.finalState
    let I := auxiliaryLiftFirstPeriodizeStage G ρ φ.spin ⟨H.interface.val, H.interface_relative_finite⟩
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 = 0 → T = ρ) ∧
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 → tetris 0 T = ρ) ∧
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 = 0 → F = T) ∧
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 → tetris 1 F = T ∧ HasFiberEnds 1 T) ∧
    tetris 2 I = F := by
  intro T F I
  let O : SosFinitePlanarState φ.spin := ⟨φ.spin, by simp⟩
  let V : SosFinitePlanarState φ.spin := ⟨H.interface.val, H.interface_relative_finite⟩
  obtain ⟨hT, hF, _⟩ := auxiliaryLiftFirst_planarHistory_periodized_surfaces S h₃ H
  have sT (c : Cube) (hc : H.lower.intermediate.val c ≠ φ.spin c) := hH c (Or.inl hc)
  have sF (c : Cube) (hc : H.lower.finalState.val c ≠ φ.spin c) := hH c (Or.inr (Or.inl hc))
  have sI (c : Cube) (hc : V.val c ≠ φ.spin c) := hH c (Or.inr (Or.inr hc))
  have eO : auxiliaryLiftFirstPeriodizeStage G ρ φ.spin O = ρ := periodized_empty _
  have outer := periodizedStep_of_collars h₃ P hP hM root ht H.lower.intermediate O hφ sT
    (fun _ hc => (hc rfl).elim) 0 (planarHistory_state_ends _ 0 (φ.ends 0)) (φ.ends 0)
    (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 φ.monotone) 0)
    H.lower.spinConstraints.1 (eO.symm ▸ ⟨auxiliaryReference_periodic S, auxiliaryReference_hasVerticalEnds S h₃⟩)
    (fun _ hc _ hf => auxiliaryLiftFirst_planarOuterCollar_in_expanded H hW hc hf)
  rw [eO] at outer
  have inner := periodizedStep_of_collars h₃ P hP hM root ht H.lower.finalState H.lower.intermediate
    hφ sF sT 1 (planarHistory_state_ends _ 1 (φ.ends 1)) (planarHistory_state_ends _ 1 (φ.ends 1))
    H.lower.spinConstraints.2.2.1 H.lower.spinConstraints.2.1 hT
    (fun _ hc _ hf => auxiliaryLiftFirst_planarInnerCollar_in_expanded H hW sT hc hf)
  have third := periodizedStep_of_collars h₃ P hP hM root ht V H.lower.finalState
    hφ sI sF 2 (planarHistory_state_ends _ 2 (φ.ends 2)) (planarHistory_state_ends _ 2 (φ.ends 2))
    H.lower.spinConstraints.2.2.2.2 H.sorted hF
    (fun _ hc _ hf => auxiliaryLiftFirst_planarThirdCollar_in_expanded H hW sF hc hf)
  exact ⟨outer.1, outer.2, inner.1,
    fun hi => ⟨inner.2 hi, auxiliarySector_hasFiberEnds_of_cylSurface S h₃ hT 1 hi⟩, third.2 h₃.ne'⟩

end
end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerAnchors
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockColumns
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.GraphSurfacePaths
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Agreement of the lower sorting columns on the common lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- An anchored source dot determines the entire translated antitone column. -/
theorem anchoredColumn_eq {W : Set HexVertex} (i : Fin 3) (z : Square)
    {τ τ' : Cube → Bool} {h : Square → ℤ} {t : Cube}
    (hg : AxisHeightGraph i τ h) (hτ' : AntitoneIn i τ')
    (hcopy : ∀ x, MeetsW W x → τ' (x + t) = τ x)
    (hdot : ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot i z (h z)).1, v ∈ W) :
    ∀ k, τ' (axisColumnCube i z k + t) = τ (axisColumnCube i z k) := by
  let f := axisColumnDot i z (h z)
  obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty f.1
  obtain ⟨j, hj⟩ := face_mem_hexTri f.1.1 f.1.2 v hv
  obtain ⟨l, hl⟩ := face_mem_hexTri_succ f.1.1 f.1.2 v hv
  have hlo : MeetsW W (axisColumnCube i z (h z - 1)) := ⟨j, hj ▸ hdot v hv⟩
  have hhi : MeetsW W (axisColumnCube i z (h z)) := by
    refine ⟨l, ?_⟩
    have hs : f.1.1 + TiltedIsing.unitVec f.1.2 = axisColumnCube i z (h z) := by
      change axisColumnCube i z (h z - 1) + TiltedIsing.unitVec i = _
      rw [← axisColumnCube_succ]
      congr 1
      omega
    rw [← hs, ← hl]
    exact hdot v hv
  let g (k : ℤ) := τ' (axisColumnCube i z k + t)
  have ha : Antitone g := antitone_int_of_succ_le (by
    intro k
    have hs : stepCube (axisColumnCube i z k + t) i = axisColumnCube i z (k + 1) + t := by
      have step (x : Cube) : stepCube x i = x + TiltedIsing.unitVec i := by
        fin_cases i <;> rcases x with ⟨x, y, w⟩ <;>
          simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.add_def]
      rw [step, axisColumnCube_succ, add_right_comm]
    change τ' (axisColumnCube i z (k + 1) + t) ≤ τ' (axisColumnCube i z k + t)
    rw [← hs]
    exact hτ' _)
  have ht : g (h z - 1) = true := (hcopy _ hlo).trans (by rw [hg]; simp)
  have hf : g (h z) = false := (hcopy _ hhi).trans (by rw [hg]; simp)
  intro k
  exact (antitone_column_of_dot ha (h z) ht hf k).trans (hg z k).symm

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The actual lower-stage copies agree on the complete reference columns
in the outer and inner collars of every anchored change (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
For an inner change the anchored dot is taken on the intermediate
configuration, so it includes dots created by the outer stage. -/
theorem auxiliaryNormalizedBlock_lowerStageCopy_referenceColumns
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N)
    (h₃ : AuxiliarySectorVerticalActive S₀) (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let φ := auxiliaryReference S₀
    let G := matchingPeriodHom N
    ∃ T' S' : Cube → Bool,
      CylPeriodic G T' ∧ CylPeriodic G S' ∧ AntitoneIn 1 T' ∧ AntitoneIn 2 T' ∧
      AntitoneIn 2 S' ∧
      (∀ c, MeetsW W c → T' (c - D) = T (c - A) ∧ S' (c - D) = S (c - A)) ∧
      AuxiliaryStageCopySupport N W A D φ T T' ∧ AuxiliaryStageCopySupport N W A D φ S S' ∧
      (∀ c, S' (c - D) ≠ T' (c - D) ↔
        ∃ d : Λ, let x := c - G d
          IsWCube W x ∧ S (x - A) ≠ T (x - A)) ∧
      (T = φ → T' = matchingSurface N) ∧ (S = T → S' = T') ∧
      (∀ c, IsWCube W c → T c ≠ φ c → ∀ z ∈ nbhd2 {axisPlanePoint 0 c}, ∀ k : ℤ,
        matchingSurface N (axisColumnCube 0 z k + (A - D)) = φ (axisColumnCube 0 z k)) ∧
      (∀ c, IsWCube W c → S c ≠ T c → ∀ z ∈ nbhd2 {axisPlanePoint 1 c}, ∀ k : ℤ,
        T' (axisColumnCube 1 z k + (A - D)) = T (axisColumnCube 1 z k)) := by
  intro a b A D W T S φ G
  obtain ⟨T', S', hpT, hpS, ht₁, ht₂, hs₂, hcopy, hTchange, hSchange, hchange, hTId, hSId⟩ :=
    auxiliaryNormalizedBlock_lowerStageCopy U s B P hP root hM hW N hN height
  refine ⟨T', S', hpT, hpS, ht₁, ht₂, hs₂, hcopy, hTchange, hSchange, hchange, hTId, hSId, ?_⟩
  have hA : diagProj A = 0 := by simp [A, diagProj]
  have meets (c : Cube) (hc : MeetsW W c) : MeetsW W (c + A) := by
    obtain ⟨j, hj⟩ := hc
    exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
  have hφcopy (c : Cube) (hc : MeetsW W c) : matchingSurface N (c + (A - D)) = φ c := by
    have he := auxiliaryRootedReference_spin_eq_of_meets (S₀).planeMatching N P hM hN root height
      (c + A) (meets c hc)
    change φ (c + A - A) = matchingSurface N (c + A - D) at he
    rw [add_sub_cancel_right] at he
    simpa only [sub_eq_add_neg, add_assoc] using he.symm
  have hTcopy (c : Cube) (hc : MeetsW W c) : T' (c + (A - D)) = T c := by
    have he := (hcopy (c + A) (meets c hc)).1
    change T' (c + A - D) = T (c + A - A) at he
    rw [add_sub_cancel_right] at he
    simpa only [sub_eq_add_neg, add_assoc] using he
  constructor
  · intro c hc hchange z hz
    have h0 : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 0 ≠ 0 :=
      fun he => hchange (congrFun (B.val.outerStep.1 he) c)
    let H (z : Square) := charge (axisDefectSupport.axisFiber 0 φ z)
    have hg : AxisHeightGraph 0 φ H := axisHeightGraph_of_antitone 0 φ
      (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S₀) 0)
      (auxiliaryReference_hasFiberEnds S₀ 0 h0)
    have hNorder := antitoneIn_of_isMonotoneSurface
      (isMonotoneSurface_of_monotone3 (matchingSurface_monotone N)) 0
    exact anchoredColumn_eq 0 z hg hNorder hφcopy
      (auxiliaryNormalizedBlock_outerCollar_in_lift U s B P root hW h₃ hc hchange _
        (axisColumnDot_mem 0 φ H hg _ z hz))
  · intro c hc hchange z hz
    have h1 : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 1 ≠ 0 :=
      fun he => hchange (congrFun (B.val.innerStep.1 he) c)
    let H (z : Square) := charge (axisDefectSupport.axisFiber 1 T z)
    have hg : AxisHeightGraph 1 T H := axisHeightGraph_of_antitone 1 T
      (sosBudget_hmsos_antitone T B.val.history.lower.intermediateHmsos) (B.val.innerStep.2 h1).2.1
    exact anchoredColumn_eq 1 z hg ht₁ hTcopy
      (auxiliaryNormalizedBlock_innerCollar_in_lift U s B P root hW hc hchange _
        (axisColumnDot_mem 1 T H hg _ z hz))

end TiltedIsing.Impl.RG

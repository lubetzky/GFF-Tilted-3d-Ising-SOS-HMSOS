-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartExpandedRecovery
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartWindowLocalization
public import TiltedIsing.Impl.Interface.InterfaceBallBox
import TiltedIsing.Impl.Interface.InterfaceBallAgreement
import TiltedIsing.Impl.Interface.InterfaceBallKeep
import TiltedIsing.Impl.RG.PeriodicLocalityOutputChart

/-! # Common box for the exact lifted diagonal window

The reference faces of the actual planar window determine a coordinate
box of width linear in the radius. Enlarging the box for third-stage
anchoring preserves a linear bound on its diagonal projection.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- The common planar faces of the ball fit in a coordinate box and its
whole enlarged chart lies in an explicit diagonal coordinate ball. -/
theorem interfaceWindowBox_exists_of_planar_ball
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (o : DiagonalPoint) (r : ℝ) (hr : 0 ≤ r) :
    let F := {q ∈ orientedReferenceFaces φ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1,
      ∀ p ∈ triangleRegion v, periodDistance true p o < r}
    let K : ℤ := ⌈3 * r⌉ + 6
    let ω := 8 * K
    ∃ L U : Fin 3 → ℤ,
      (∀ j, U j - L j ≤ ω) ∧
      (∀ q ∈ F, q.1.1 ∈ planarHistory_cubeBox L U) ∧
      ∀ x ∈ planarHistory_boxWindow (interfaceBoxLower L ω) (interfaceBoxUpper U ω),
        hexL1 (diagProj x) (⌊o.1⌋, ⌊o.2⌋) ≤ 49 * K + 8 := by
  intro F K ω
  let p : HexCoord := (⌊o.1⌋, ⌊o.2⌋)
  have hK : 0 ≤ K := by
    have : 0 ≤ ⌈3 * r⌉ := Int.ceil_nonneg (by positivity)
    exact le_trans this (by dsimp [K]; omega)
  have hω : 0 ≤ ω := by dsimp [ω]; omega
  have hnear (q : OrientedReferenceFace) (hq : q ∈ F) : hexL1 (diagProj q.1.1) p ≤ K := by
    let v := (plaquetteEdge q.1.1 q.1.2).1
    have hv : periodDistance true (triangleCenter v) o < r :=
      hq.2 v (by simp [v, projectedPlaquetteTriangles]) _ (triangleCenter_mem_region v)
    have h := interfaceBallTriangle_hexL1_lt o r v _ (triangleCenter_mem_region v) hv
    have hcast : (hexL1 v.1 p : ℝ) < ((⌈3 * r⌉ + 4 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.le_ceil (3 * r)]
    have hb := plaquetteEdge_black_near q.1.1 q.1.2
    have htri := hexL1_triangle (diagProj q.1.1) v.1 p
    have hcast' : hexL1 v.1 p ≤ ⌈3 * r⌉ + 4 := by exact_mod_cast hcast.le
    dsimp only [K, v] at *
    omega
  have hcenter : ∃ s : Cube, hexL1 (diagProj s) p ≤ K ∧
      ∀ q ∈ F, ∀ j : Fin 3, |cubeCoord q.1.1 j - cubeCoord s j| ≤ 4 * K := by
    by_cases hne : F.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      refine ⟨q₀.1.1, hnear q₀ hq₀, fun q hq j => ?_⟩
      have hm := periodicReference_monotone3 φ hφ
      obtain ⟨h₁, h₂⟩ := orientedReferenceFace_occupied hm hq.1
      obtain ⟨h₃, h₄⟩ := orientedReferenceFace_occupied hm hq₀.1
      have hc := monotone3_plaquette_cubes_close hm h₂ h₁ h₄ h₃ j
      have ht := hexL1_triangle (diagProj q.1.1) p (diagProj q₀.1.1)
      rw [hexL1_comm p] at ht
      linarith [hnear q hq, hnear q₀ hq₀]
    · refine ⟨(p.1, p.2, 0), ?_, fun q hq => (hne ⟨q, hq⟩).elim⟩
      simpa [diagProj, hexL1] using hK
  obtain ⟨s, hs, hcoords⟩ := hcenter
  let L := fun j => cubeCoord s j - 4 * K
  let U := fun j => cubeCoord s j + 4 * K
  refine ⟨L, U, (fun j => by dsimp [L, U, ω]; omega),
    (fun q hq => (planarHistory_mem_cubeBox L U q.1.1).mpr ?_), ?_⟩
  · intro j
    have hp := abs_le.mp (hcoords q hq j)
    dsimp [L, U]
    omega
  · intro x hx
    have hx' : ∀ j, interfaceBoxLower L ω j - 1 ≤ cubeCoord x j ∧
        cubeCoord x j ≤ interfaceBoxUpper U ω j + 1 :=
      (planarHistory_mem_cubeBox _ _ x).mp hx
    have hb (j : Fin 3) : |cubeCoord x j - cubeCoord s j| ≤ 12 * K + 2 := by
      have hl := interfaceBoxLower_ge L ω hω j
      have hu := interfaceBoxUpper_le U ω hω j
      obtain ⟨h₁, h₂⟩ := hx' j
      apply abs_le.mpr
      dsimp [L, U, ω] at hl hu h₁ h₂
      omega
    have hdiff (u v w z : ℤ) : |(u - v) - (w - z)| ≤ |u - w| + |v - z| := by
      rw [show (u - v) - (w - z) = (u - w) - (v - z) by ring]
      exact abs_sub _ _
    have hd : hexL1 (diagProj x) (diagProj s) ≤ 48 * K + 8 := by
      have h₀ := hdiff x.1 x.2.2 s.1 s.2.2
      have h₁ := hdiff x.2.1 x.2.2 s.2.1 s.2.2
      have h₂ := hb 0
      have h₃ := hb 1
      have h₄ := hb 2
      change |x.1 - s.1| ≤ _ at h₂
      change |x.2.1 - s.2.1| ≤ _ at h₃
      change |x.2.2 - s.2.2| ≤ _ at h₄
      change |(x.1 - x.2.2) - (s.1 - s.2.2)| +
        |(x.2.1 - x.2.2) - (s.2.1 - s.2.2)| ≤ _
      omega
    have htri := hexL1_triangle (diagProj x) (diagProj s) p
    change hexL1 (diagProj x) p ≤ _
    omega

end
end TiltedIsing.Impl.Interface

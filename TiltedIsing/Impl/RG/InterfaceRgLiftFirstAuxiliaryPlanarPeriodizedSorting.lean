-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPeriodizedBonds
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSorting
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns

/-! # Reverse sorting on the embedded planar sheet -/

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

/-- Periodization of two stages commutes with taking their spin difference,
including where an earlier change is canceled by the later step. -/
theorem auxiliaryLiftFirst_periodizeStages_diff_iff
    (P : TorusPartialMatching Λ) (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    {ψ : Cube → Bool} (σ τ : SosFinitePlanarState ψ)
    (hψ : ∀ c, MeetsW (P.liftComponent root) c → ψ c = ρ c)
    (hσ : ∀ c, σ.val c ≠ ψ c → IsWCube (P.liftComponent root) c)
    (hτ : ∀ c, τ.val c ≠ ψ c → IsWCube (P.liftComponent root) c)
    (c : Cube) :
    auxiliaryLiftFirstPeriodizeStage G ρ ψ σ c ≠ auxiliaryLiftFirstPeriodizeStage G ρ ψ τ c ↔
      ∃ p : Λ, σ.val (c - G p) ≠ τ.val (c - G p) := by
  let W := P.liftComponent root
  have read (p : Λ) (hp : IsWCube W (c - G p)) (θ : SosFinitePlanarState ψ)
      (hθ : ∀ d, θ.val d ≠ ψ d → IsWCube W d) :
      auxiliaryLiftFirstPeriodizeStage G ρ ψ θ c = θ.val (c - G p) := by
    calc
      _ = auxiliaryLiftFirstPeriodizeStage G ρ ψ θ (c - G p + G p) := by rw [sub_add_cancel]
      _ = _ := (auxiliaryLiftFirst_periodizeStage_periodic_of_periodic G
        (auxiliaryReference_periodic S) θ p _).trans
        (auxiliaryLiftFirst_periodizeStage_trace_of_sheet P root ht θ hψ hθ _ ⟨0, hp 0⟩)
  have diff (p : Λ) (hp : IsWCube W (c - G p)) :
      auxiliaryLiftFirstPeriodizeStage G ρ ψ σ c ≠ auxiliaryLiftFirstPeriodizeStage G ρ ψ τ c ↔
        σ.val (c - G p) ≠ τ.val (c - G p) := by rw [read p hp σ hσ, read p hp τ hτ]
  constructor
  · intro hc
    by_cases h : auxiliaryLiftFirstPeriodizeStage G ρ ψ σ c = ρ c
    · obtain ⟨p, hp⟩ := (auxiliaryLiftFirst_periodizeStage_change_iff τ c).mp
        (fun h' => hc (h.trans h'.symm))
      exact ⟨p, (diff p (hτ _ hp)).mp hc⟩
    · obtain ⟨p, hp⟩ := (auxiliaryLiftFirst_periodizeStage_change_iff σ c).mp h
      exact ⟨p, (diff p (hσ _ hp)).mp hc⟩
  · rintro ⟨p, hp⟩
    apply (diff p ?_).mpr hp
    by_cases h : σ.val (c - G p) = ψ (c - G p)
    · exact hτ _ (fun h' => hp (h.trans h'.symm))
    · exact hσ _ h

/-- In the reverse comparison, an anchored planar column reads its whole
destination column. Uniqueness of the sorting dot excludes changes coming
from any other period sheet. -/
theorem auxiliaryLiftFirst_periodizeStages_column_of_dot
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    {ψ : Cube → Bool} (σ τ : SosFinitePlanarState ψ)
    (hψ : ∀ c, MeetsW (P.liftComponent root) c → ψ c = ρ c)
    (hσ : ∀ c, σ.val c ≠ ψ c → IsWCube (P.liftComponent root) c)
    (hτ : ∀ c, τ.val c ≠ ψ c → IsWCube (P.liftComponent root) c)
    (i : Fin 3) {H : Square → ℤ} (hg : AxisHeightGraph i τ.val H)
    (hm : AntitoneIn i (auxiliaryLiftFirstPeriodizeStage G ρ ψ τ))
    (dots : ∀ x, σ.val x ≠ τ.val x →
      ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot i (axisProjection i x) (H (axisProjection i x))).1,
        v ∈ P.liftComponent root)
    (x : Cube)
    (hx : ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot i (axisProjection i x) (H (axisProjection i x))).1,
      v ∈ P.liftComponent root) :
    ∀ y, axisProjection i y = axisProjection i x →
      auxiliaryLiftFirstPeriodizeStage G ρ ψ σ y = σ.val y ∧
      auxiliaryLiftFirstPeriodizeStage G ρ ψ τ y = τ.val y := by
  let W := P.liftComponent root
  let A := auxiliaryLiftFirstPeriodizeStage G ρ ψ σ
  let B := auxiliaryLiftFirstPeriodizeStage G ρ ψ τ
  have per : CylPeriodic G B :=
    auxiliaryLiftFirst_periodizeStage_periodic_of_periodic G (auxiliaryReference_periodic S) τ
  have cols (z : Cube) (hz : ∀ v ∈
      projectedPlaquetteTriangles (axisColumnDot i (axisProjection i z) (H (axisProjection i z))).1,
      v ∈ W) (k : ℤ) :
      B (axisColumnCube i (axisProjection i z) k) = τ.val (axisColumnCube i (axisProjection i z) k) := by
    simpa only [add_zero] using anchoredColumn_eq (t := 0) i (axisProjection i z) hg hm
      (fun c hc => by simpa only [add_zero] using
        auxiliaryLiftFirst_periodizeStage_trace_of_sheet P root ht τ hψ hτ c hc)
      hz k
  intro y hy
  have hc : axisColumnCube i (axisProjection i y) (cubeCoord y i) = y := by
    fin_cases i <;> rcases y with ⟨a, b, c⟩ <;> rfl
  have href := cols x hx (cubeCoord y i)
  rw [← hy, hc] at href
  refine ⟨?_, href⟩
  by_cases h : σ.val y = τ.val y
  · have hAB : A y = B y := by
      by_contra hn
      obtain ⟨p, hp⟩ := (auxiliaryLiftFirst_periodizeStages_diff_iff P root ht σ τ hψ hσ hτ y).mp hn
      have shift : axisProjection i (y - G p) + axisProjection i (G p) = axisProjection i x := by
        rw [← map_add, sub_add_cancel, hy]
      have hs := (lowerCollar_period S.planeMatching S.planeMatching P hP hM hM root i hg per (t := 0)
        hx (dots (y - G p) hp)
        (fun k => by simpa only [add_zero] using cols x hx k)
        (fun k => by simpa only [add_zero] using cols (y - G p) (dots (y - G p) hp) k) p shift).1
      rw [ht, AddSubgroup.mem_bot] at hs
      exact (by simpa only [hs, map_zero, sub_zero] using hp : σ.val y ≠ τ.val y) h
    exact hAB.trans (href.trans h.symm)
  · have hyW : IsWCube W y := by
      by_cases e : σ.val y = ψ y
      · exact hτ y (fun e' => h (e.trans e'.symm))
      · exact hσ y e
    exact auxiliaryLiftFirst_periodizeStage_trace_of_sheet P root ht σ hψ hσ y ⟨0, hyW 0⟩

end
end TiltedIsing.Impl.RG

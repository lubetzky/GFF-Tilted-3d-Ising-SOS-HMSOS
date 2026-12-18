-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPeriodizedEnds

/-! # Bond traces of periodized planar stages -/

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

/-- Every periodized change is a translate of a change on the chosen sheet. -/
theorem auxiliaryLiftFirst_periodizeStage_change_iff
    {ψ : Cube → Bool} (σ : SosFinitePlanarState ψ) (c : Cube) :
    auxiliaryLiftFirstPeriodizeStage G ρ ψ σ c ≠ ρ c ↔
      ∃ p : Λ, σ.val (c - G p) ≠ ψ (c - G p) := by
  let q : Cube → Cube ⧸ (G).range := QuotientAddGroup.mk
  let D := {d | σ.val d ≠ ψ d}
  have hq : q c ∈ q '' D ↔ ∃ p : Λ, c - G p ∈ D := by
    constructor
    · rintro ⟨d, hd, he⟩
      obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he.symm
      exact ⟨p, (sub_eq_iff_eq_add.mpr (by rw [hp]; abel) : c - G p = d).symm ▸ hd⟩
    · rintro ⟨p, hp⟩
      exact ⟨c - G p, hp, QuotientAddGroup.eq_iff_sub_mem.mpr ⟨-p, by simp⟩⟩
  change (if q c ∈ q '' D then !ρ c else ρ c) ≠ ρ c ↔ ∃ p : Λ, c - G p ∈ D
  rw [← hq]
  by_cases h : q c ∈ q '' D <;> cases ρ c <;> simp [h]

/-- A bond incident to a periodized change of either stage is read in
one translated sheet. Its two endpoints use the same period, for both stages. -/
theorem auxiliaryLiftFirst_periodizeStages_bond_trace
    (P : TorusPartialMatching Λ) (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    {ψ : Cube → Bool} (σ τ : SosFinitePlanarState ψ)
    (hψ : ∀ c, MeetsW (P.liftComponent root) c → ψ c = ρ c)
    (hσ : ∀ c, σ.val c ≠ ψ c → IsWCube (P.liftComponent root) c)
    (hτ : ∀ c, τ.val c ≠ ψ c → IsWCube (P.liftComponent root) c)
    (c : Cube) (i : Fin 3)
    (h : let d := c + TiltedIsing.unitVec i
      let A := auxiliaryLiftFirstPeriodizeStage G ρ ψ σ
      let B := auxiliaryLiftFirstPeriodizeStage G ρ ψ τ
      A c ≠ ρ c ∨ A d ≠ ρ d ∨ B c ≠ ρ c ∨ B d ≠ ρ d) :
    ∃ p : Λ, let x := c - G p
      let y := x + TiltedIsing.unitVec i
      let A := auxiliaryLiftFirstPeriodizeStage G ρ ψ σ
      let B := auxiliaryLiftFirstPeriodizeStage G ρ ψ τ
      MeetsW (P.liftComponent root) x ∧ MeetsW (P.liftComponent root) y ∧
        A c = σ.val x ∧ A (c + TiltedIsing.unitVec i) = σ.val y ∧
        B c = τ.val x ∧ B (c + TiltedIsing.unitVec i) = τ.val y := by
  let u := TiltedIsing.unitVec i
  let W := P.liftComponent root
  have near : ∃ p : Λ, MeetsW W (c - G p) ∧ MeetsW W (c - G p + u) := by
    have left (θ : SosFinitePlanarState ψ)
        (hθ : ∀ d, θ.val d ≠ ψ d → IsWCube W d)
        (hc : auxiliaryLiftFirstPeriodizeStage G ρ ψ θ c ≠ ρ c) :
        ∃ p : Λ, MeetsW W (c - G p) ∧ MeetsW W (c - G p + u) := by
      obtain ⟨p, hp⟩ := (auxiliaryLiftFirst_periodizeStage_change_iff θ c).mp hc
      have hw := hθ _ hp
      exact ⟨p, ⟨0, hw 0⟩, auxiliaryFaceNeighbor_meets hw ⟨i, Or.inl rfl⟩⟩
    have right (θ : SosFinitePlanarState ψ)
        (hθ : ∀ d, θ.val d ≠ ψ d → IsWCube W d)
        (hc : auxiliaryLiftFirstPeriodizeStage G ρ ψ θ (c + u) ≠ ρ (c + u)) :
        ∃ p : Λ, MeetsW W (c - G p) ∧ MeetsW W (c - G p + u) := by
      obtain ⟨p, hp⟩ := (auxiliaryLiftFirst_periodizeStage_change_iff θ (c + u)).mp hc
      rw [show c + u - G p = c - G p + u by abel] at hp
      have hw := hθ _ hp
      exact ⟨p, auxiliaryFaceNeighbor_meets hw ⟨i, Or.inr rfl⟩, ⟨0, hw 0⟩⟩
    rcases h with hc | hc | hc | hc
    · exact left σ hσ hc
    · exact right σ hσ hc
    · exact left τ hτ hc
    · exact right τ hτ hc
  obtain ⟨p, hx, hy⟩ := near
  have read (θ : SosFinitePlanarState ψ)
      (hθ : ∀ d, θ.val d ≠ ψ d → IsWCube W d)
      (z : Cube) (hz : MeetsW W (z - G p)) :
      auxiliaryLiftFirstPeriodizeStage G ρ ψ θ z = θ.val (z - G p) := by
    calc
      _ = auxiliaryLiftFirstPeriodizeStage G ρ ψ θ (z - G p + G p) := by rw [sub_add_cancel]
      _ = auxiliaryLiftFirstPeriodizeStage G ρ ψ θ (z - G p) :=
        auxiliaryLiftFirst_periodizeStage_periodic_of_periodic G (auxiliaryReference_periodic S) θ p _
      _ = _ := auxiliaryLiftFirst_periodizeStage_trace_of_sheet P root ht θ hψ hθ _ hz
  have e : c + u - G p = c - G p + u := by abel
  exact ⟨p, hx, hy, read σ hσ c hx, e ▸ read σ hσ (c + u) (e.symm ▸ hy),
    read τ hτ c hx, e ▸ read τ hτ (c + u) (e.symm ▸ hy)⟩

/-- The periodized intermediate and final lower states retain their required
directional orders. Unchanged bonds use the order of the cylindrical reference. -/
theorem auxiliaryLiftFirst_periodizeStage_antitone
    (P : TorusPartialMatching Λ) (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    {ψ : Cube → Bool} (σ : SosFinitePlanarState ψ)
    (hψ : ∀ c, MeetsW (P.liftComponent root) c → ψ c = ρ c)
    (hσ : ∀ c, σ.val c ≠ ψ c → IsWCube (P.liftComponent root) c)
    (i : Fin 3) (hmono : AntitoneIn i σ.val) :
    AntitoneIn i (auxiliaryLiftFirstPeriodizeStage G ρ ψ σ) := by
  let A := auxiliaryLiftFirstPeriodizeStage G ρ ψ σ
  have step (x : Cube) : stepCube x i = x + TiltedIsing.unitVec i := by
    fin_cases i <;> simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.add_def]
  intro c
  change A (stepCube c i) ≤ A c
  by_cases hc : A c = ρ c
  · by_cases hd : A (stepCube c i) = ρ (stepCube c i)
    · rw [hc, hd]
      exact antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) i c
    · obtain ⟨p, _, _, e₁, e₂, _, _⟩ :=
        auxiliaryLiftFirst_periodizeStages_bond_trace P root ht σ σ hψ hσ hσ c i
          (Or.inr (Or.inl (step c ▸ hd)))
      dsimp [A]
      rw [step, e₁, e₂, ← step]
      exact hmono _
  · obtain ⟨p, _, _, e₁, e₂, _, _⟩ :=
      auxiliaryLiftFirst_periodizeStages_bond_trace P root ht σ σ hψ hσ hσ c i (Or.inl hc)
    dsimp [A]
    rw [step, e₁, e₂, ← step]
    exact hmono _

end
end TiltedIsing.Impl.RG

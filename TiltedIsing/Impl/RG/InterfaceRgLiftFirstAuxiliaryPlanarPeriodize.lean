-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarStage
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Periodizing the planar lift-first changes -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Apply the planar spin differences on every physical period translate.
The reference spin, rather than a chosen representative, gives the spin
off the projected change set. -/
def auxiliaryLiftFirstPeriodizeStage {L : Type*} [AddCommGroup L] (G : L →+ Cube)
    (φ ψ : Cube → Bool) (σ : SosFinitePlanarState ψ) (c : Cube) : Bool :=
  if (QuotientAddGroup.mk c : Cube ⧸ G.range) ∈
      (QuotientAddGroup.mk : Cube → Cube ⧸ G.range) '' {d | σ.val d ≠ ψ d}
    then !φ c else φ c

theorem auxiliaryLiftFirst_periodizeStage_periodic_of_periodic {L : Type} [AddCommGroup L]
    (G : L →+ Cube) {φ ψ : Cube → Bool} (hφ : CylPeriodic G φ) (σ : SosFinitePlanarState ψ) :
    CylPeriodic G (auxiliaryLiftFirstPeriodizeStage G φ ψ σ) := by
  intro p c
  have hq : (QuotientAddGroup.mk (c + G p) : Cube ⧸ G.range) = QuotientAddGroup.mk c :=
    QuotientAddGroup.eq_iff_sub_mem.mpr ⟨p, by abel⟩
  unfold auxiliaryLiftFirstPeriodizeStage
  rw [hq, hφ]

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). For each of the three actual
-- stages on an embedded lift, periodizing its exact finite spin
-- differences recovers that entire stage of the cylindrical history.
theorem auxiliaryLiftFirst_periodize_planarStage
    (h₃ : AuxiliarySectorVerticalActive S) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (σ : Cube → Bool)
    (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface)
    (ψ : Cube → Bool) :
    auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) ψ
      (auxiliaryLiftFirstPlanarStage X h₃ P hP root htrivial hW σ hσ ψ) = σ := by
  let q : Cube → Cube ⧸ (auxiliaryPeriodMap S).range := QuotientAddGroup.mk
  let D := {c | σ c ≠ auxiliaryReference S c}
  have hper : CylPeriodic G σ := by
    rcases hσ with rfl | rfl | rfl
    · exact X.history.lower.intermediatePeriodic.1
    · exact X.history.lower.finalPeriodic.1
    · exact X.history.interfaceAdmissible.1
  have hm (c : Cube) : q c ∈ q '' D ↔ c ∈ D := by
    constructor
    · rintro ⟨d, hd, he⟩
      obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
      have hdc : c + G p = d := by rw [hp]; abel
      change σ d ≠ auxiliaryReference S d at hd
      rwa [← hdc, hper, auxiliaryReference_periodic S] at hd
    · exact fun hc => Set.mem_image_of_mem _ hc
  have hb := auxiliaryLiftFirst_planarStage_changeBijOn X P hP root htrivial hW σ hσ
  have hs := auxiliaryLiftFirstPlanarStage_support X h₃ P hP root htrivial hW σ hσ ψ
  funext c
  unfold auxiliaryLiftFirstPeriodizeStage
  rw [hs, hb.image_eq]
  change (if q c ∈ q '' D then !auxiliaryReference S c else auxiliaryReference S c) = σ c
  rw [if_congr (hm c) rfl rfl]
  by_cases hc : σ c = auxiliaryReference S c
  · rw [ite_eq_right (show c ∉ D from not_ne_iff.mpr hc), hc]
  · rw [ite_eq_left (show c ∈ D from hc)]
    cases hs : σ c <;> cases hr : auxiliaryReference S c <;> simp_all

/-- The periodic stage is recovered from the certified finite change set
of any planar representative on the chosen sheet. -/
theorem auxiliaryLiftFirst_periodizeStage_eq_of_exact_support
    (h₃ : AuxiliarySectorVerticalActive S) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (σ : Cube → Bool)
    (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface)
    {ψ : Cube → Bool} (τ : SosFinitePlanarState ψ)
    (hs : {c | τ.val c ≠ ψ c} =
      {c | IsWCube (P.liftComponent root) c ∧ σ c ≠ auxiliaryReference S c}) :
    auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) ψ τ = σ := by
  let A := auxiliaryLiftFirstPlanarStage X h₃ P hP root htrivial hW σ hσ ψ
  have ha := auxiliaryLiftFirstPlanarStage_support X h₃ P hP root htrivial hW σ hσ ψ
  have he : auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) ψ τ =
      auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) ψ A := by
    funext c
    unfold auxiliaryLiftFirstPeriodizeStage
    rw [hs, ha]
  exact he.trans (auxiliaryLiftFirst_periodize_planarStage X h₃ P hP root htrivial hW σ hσ ψ)

end
end TiltedIsing.Impl.RG

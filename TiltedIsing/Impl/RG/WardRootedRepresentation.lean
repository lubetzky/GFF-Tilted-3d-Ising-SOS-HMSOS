-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedCarryMass
public import TiltedIsing.Impl.RG.WardBelowVolume
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock

/-- A positive even rooted coefficient row with finite variation. Its
field addresses and source addresses remain in the original length units. -/
structure RootedWardWord where
  fields : ℕ
  sources : ℕ
  positive : 0 < fields
  even : Even fields
  hasSource : 0 < sources
  colors : Fin fields → Bool × Bool
  directions : Fin fields → List (Fin 2)
  directions_le : ∀ i, (directions i).length ≤ 2
  coefficient : VectorMeasure (Slots fields sources) ℂ
  finite_variation : IsFiniteMeasure coefficient.variation

/-- A rooted family represents the actual exterior insertion on the
receiving mask, with no scalar coordinate and a bound on its total
weighted variation. -/
def RootedWardRepresented (D : AdaptedInfraredCutoffData) (L : ℝ)
    (hT : 0 < (packet7InitialRadius D / 2)*L) (κ ρ : ℝ)
    (j : ℕ) (x : Field D L) (a : ℝ≥0∞) : Prop :=
  let T := (packet7InitialRadius D / 2)*L
  let R := ((2 : ℝ)^j)⁻¹
  letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos (by norm_num) _)) hT⟩
  let Q := nativeReceivingLowModeProjection (packet7InitialRadius D) L j
  scalarPart x = 0 ∧
  ∃ (I : Type) (U : I → RootedWardWord), Countable I ∧
    (∀ u, HasSum (fun i => (basis _).coord u (Q (rootedJetWord D L
      (U i).colors (U i).directions (U i).coefficient))) ((basis _).coord u (Q x))) ∧
    (∑' i, rootedJetMass T κ ρ R (U i).directions (U i).coefficient) ≤ a

private theorem pointWord_scalarPart_eq_zero (D : AdaptedInfraredCutoffData) (L : ℝ)
    {f m : ℕ} (hf : 0 < f) (β : Fin f → Bool × Bool) (y : Slots f m) :
    scalarPart (pointWord D L β y) = 0 := by
  unfold scalarPart pointWord
  exact coord_wedge_eq_zero_of_card_ne _ ∅ (2*irDim (packet7InitialRadius D) L) (by omega)
    (by simpa only [Finset.card_empty] using hf.ne)

/-- The zero insertion is represented by the empty family, which has
zero total variation. -/
theorem rootedWardRepresented_zero (D : AdaptedInfraredCutoffData) (L : ℝ)
    (hT : 0 < (packet7InitialRadius D / 2)*L) (κ ρ : ℝ) (j : ℕ) :
    RootedWardRepresented D L hT κ ρ j 0 0 := by
  unfold RootedWardRepresented
  refine ⟨map_zero _, PEmpty, PEmpty.elim, inferInstance, ?_, ?_⟩
  · intro u
    simp only [map_zero]
    exact hasSum_empty (β := PEmpty)
  · simp

/-- The actual native point words are represented at the initial scale
by their unit atoms at the prescribed positions. -/
theorem rootedWardRepresented_point (D : AdaptedInfraredCutoffData) (L : ℝ)
    (hT : 0 < (packet7InitialRadius D / 2)*L) (κ ρ ε : ℝ) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε⁻¹)
    {f m : ℕ} (hf : 0 < f) (he : Even f) (hm : 0 < m)
    (β : Fin f → Bool × Bool) (y : Slots f m) :
    RootedWardRepresented D L hT κ ρ 0 (pointWord D L β y)
      (ENNReal.ofReal (ε⁻¹^f) *
        @referenceUV_torusSteinerWeight _ _ ((packet7InitialRadius D / 2)*L) ⟨hT⟩ κ y) := by
  let T := (packet7InitialRadius D / 2)*L
  letI : Fact (0 < T) := ⟨hT⟩
  let U : RootedWardWord :=
    ⟨f, m, hf, he, hm, β, fun _ => [], fun _ => by simp, VectorMeasure.dirac y 1, by
      rw [VectorMeasure.variation_dirac, enorm_one, one_smul]
      infer_instance⟩
  refine ⟨pointWord_scalarPart_eq_zero D L hf β y, Unit, fun _ => U, inferInstance, ?_, ?_⟩
  · intro u
    simpa only [U, pointWord_rootedJetWord, Fintype.sum_unique] using
      (hasSum_fintype (fun _ : Unit =>
        (basis _).coord u (nativeReceivingLowModeProjection (packet7InitialRadius D) L 0
          (rootedJetWord D L U.colors U.directions U.coefficient))))
  · haveI : Fact (0 < 1*T) := ⟨by simpa only [one_mul] using hT⟩
    have hWeight (S : ℝ) [Fact (0 < S)] (h : S = T) (x : Slots f m) :
        referenceUV_torusSteinerWeight S κ x = referenceUV_torusSteinerWeight T κ x := by
      subst S
      rfl
    simp only [tsum_fintype, Fintype.sum_unique, U, rootedJetMass, pow_zero, inv_one,
      Real.sqrt_one, mul_one, one_pow, one_smul, ordinaryJetOrder, List.length_nil,
      Finset.sum_const_zero]
    change ENNReal.ofReal (ρ^f) *
      (∫⁻ x, referenceUV_torusSteinerWeight (1*T) κ x
        ∂(VectorMeasure.dirac y (1 : ℂ)).variation) ≤ _
    simp only [hWeight (1*T) (one_mul T)]
    exact rootedPointWord_initial_mass T κ ρ ε hρ hρε hf y

/-- At a horizon below the volume scale, the two final Ward readouts
vanish on the represented insertions. -/
theorem rootedWardRepresented_last (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L)
    (hT : 0 < (packet7InitialRadius D / 2)*L) (κ ρ : ℝ) (N : ℕ)
    (hcut : L / (2 : ℝ)^N ≤ Real.pi / (2*packet7InitialRadius D))
    (x y z : Field D L) (a b c : ℝ≥0∞)
    (hx : RootedWardRepresented D L hT κ ρ N x a)
    (hy : RootedWardRepresented D L hT κ ρ N y b)
    (hz : RootedWardRepresented D L hT κ ρ N z c) :
    scalarPart (read D g L true N 0 0 z) = 0 ∧ scalarPart (read D g L true N x y 0) = 0 :=
  ⟨read_scalar_eq_zero_of_below_volume D g L hL N hcut 0 0 z (map_zero _) (map_zero _) hz.1,
    read_scalar_eq_zero_of_below_volume D g L hL N hcut x y 0 hx.1 hy.1 (map_zero _)⟩

end TiltedIsing.Impl.RG.Weak51.WardMerger

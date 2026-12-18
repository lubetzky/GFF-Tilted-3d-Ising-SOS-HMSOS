-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardEarlierJoinMovingTrack
public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackRead
import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import TiltedIsing.Impl.RG.DensityTransferWordRescale
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.Reference.ReceivingContractions

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

set_option backward.isDefEq.respectTransparency false in
/-- On the signed plane labels, the moving track reads the native
remainder evolution and preserves parity and neutral translation. -/
theorem selectedEarlierJoinMovingTrack_masked_hasSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
    ∀ (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let w : Window := ⟨D, L, hL, 0⟩
    let Q := nativeReceivingLowModeProjection c L
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let potential := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
    let A j := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (potential j L)
    1 ≤ T →
    (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
    ∀ {H : Type} (birth : H → NativeEarlierJoinWord 2) (start lag : ℕ)
      {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0)
      (U : ∀ a, VM (birth a).degree 2) (O : ∀ j k, VM (ordinary j k).degree 0)
      (q : Fin 2 → ℤ × ℤ) (x : Alg (irDim c L)) (κ ρ : ℝ), 0 ≤ κ → 0 < ρ →
    let birthL (a : H) := {birth a with measure := U a}
    let ordinaryL j k := {ordinary j k with measure := O j k}
    (∀ z, ∏ l, finiteWindowTransferCharacter T z (q l) = 1) →
    parityMap _ x = x → (∀ z, nativeOrdinaryTranslate c L T z x = x) →
    (∀ k < start+lag, nativeReceivingVacuum D g L k ≠ 0) →
    (∀ n < lag, let j := start+n
      ‖nativeStepRatio D g j‖ ≤ 1/2 ∧
      Summable (fun r => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute (A j)) r)‖) ∧
      nativeEarlierJoinFamilyMass (ordinaryL j) T κ ρ (R j) < ⊤ ∧
      ∀ u, HasSum (fun a => (basis _).coord u (Q j (earlierJoinEval w Fin.elim0 (ordinaryL j a))))
        ((basis _).coord u (Q j (A j)))) →
    (∀ n ≤ lag, nativeEarlierJoinFamilyMass (nativeEarlierJoinTrack birthL D g L start ordinaryL n).2
      T κ ρ (R (start+n)) < ⊤) →
    (∀ u, HasSum (fun a => (basis _).coord u (Q start (earlierJoinEval w q (birthL a))))
      ((basis _).coord u (Q start x))) →
    let V := nativeEarlierJoinPlaneTrack birth D g start ordinary lag
    let M := nativeEarlierJoinMovingTrack birth D g L start ordinary U O lag
    let word (a : V.1) := {V.2 a with measure := M a}
    let J := sourceRemainderEvolution (nativeReceivingTransfer D g L) start (start+lag) x
    parityMap _ J = J ∧ (∀ z, nativeOrdinaryTranslate c L T z J = J) ∧
    ∀ u, HasSum (fun a => (basis _).coord u (Q (start+lag) (earlierJoinEval w q (word a))))
      ((basis _).coord u (Q (start+lag) J)) := by
  obtain ⟨δ, hδ, hRead⟩ := selectedEarlierJoinTrack_masked_hasSum P
  obtain ⟨δ', hδ', hTranslate⟩ := selectedReceivingTransfer_translate P
  refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
  intro i g hg L hL D c T w Q R potential A hSide hUV H birth start lag I ordinary U O q x κ ρ hκ hρ
    birthL ordinaryL hq hx hNeutral hVac hOrd hMass hBirth V M word J
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  have hSymm (n : ℕ) :
      let y := sourceRemainderEvolution (nativeReceivingTransfer D g L) start (start+n) x
      parityMap _ y = y ∧ ∀ z, nativeOrdinaryTranslate c L T z y = y := by
    induction n with
    | zero =>
      simpa only [Nat.add_zero, sourceRemainderEvolution_self, LinearMap.id_apply] using And.intro hx hNeutral
    | succ n ih =>
      rw [← Nat.add_assoc, Nat.add_one]
      simp only [sourceRemainderEvolution, ite_eq_left (Nat.le_add_right start n), LinearMap.comp_apply]
      exact ⟨parityMap_nativeReceivingTransfer D g L (start+n) ih.1,
        fun z => by
          rw [hTranslate i g (hg.trans_le (min_le_right ..)) L hL hSide (start+n) T z _, ih.2 z]⟩
  refine ⟨(hSymm lag).1, (hSymm lag).2, ?_⟩
  intro u
  obtain ⟨e, he⟩ := nativeEarlierJoinMovingTrack_eq_torus birth D g L start ordinary U O lag
  have h := hRead i g (hg.trans_le (min_le_left ..)) L hL hSide hUV birthL start lag
    ordinaryL q x κ ρ hκ hρ hq hx hNeutral hVac hOrd hMass hBirth u
  refine e.hasSum_iff.mp ?_
  refine h.congr_fun fun a => ?_
  change (basis _).coord u (Q (start+lag) (earlierJoinEval w q (word (e a)))) =
    (basis _).coord u (Q (start+lag) (earlierJoinEval w q
      ((nativeEarlierJoinTrack birthL D g L start ordinaryL lag).2 a)))
  rw [he a]

/-- The degree factor on each signed measure acts by exterior field
rescaling on its masked coordinate sum. -/
theorem earlierJoinEval_rescaled_masked_hasSum_of_read
    (w : Window) (j : ℕ) {m : ℕ} {I : Type} (row : I → NativeEarlierJoinWord m)
    [∀ a, IsFiniteMeasure (row a).measure.variation] (q : Fin m → ℤ × ℤ) (d : ℂ) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    ∀ (X : Alg (irDim c w.L)) (u : Finset (Fin (4*irDim c w.L))),
    HasSum (fun a => (basis _).coord u (Q (earlierJoinEval w q (row a)))) ((basis _).coord u (Q X)) →
    HasSum (fun a => (basis _).coord u (Q (earlierJoinEval w q
      {row a with measure := d^((row a).degree/2) • (row a).measure})))
      ((basis _).coord u (Q (rescaleEven d X))) := by
  intro c Q X u h
  obtain ⟨z, _, hQ⟩ := coord_receivingProjection c w.L j u
  have hScale (Y : Alg (irDim c w.L)) :
      (basis _).coord u (Q (rescaleEven d Y)) = d^(u.card/2) * (basis _).coord u (Q Y) := by
    simp only [Q, hQ, coord_rescaleEven, mul_left_comm]
  rw [hScale]
  refine (h.mul_left (d^(u.card/2))).congr_fun fun a => ?_
  rw [earlierJoinEval, finiteWindowTransferWord_rescale, hScale]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMarkedOrders
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAmplitudeSuccessor
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import all TiltedIsing.Impl.Reference.ReceivingParity
import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import all TiltedIsing.Impl.RG.FiniteWindowTwoVertexHistoryParity
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant

/-! # Signed raw ordinary reads over all arities -/

public section

open MeasureTheory
open scoped BigOperators ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The exact raw ordinary read before outgoing localization and field
division. The scalar vacuum log supplies resummation and the retained cut
mass supplies the absolute sum over the rows on the same grouped input. -/
theorem finiteWindowGroupedOrdinaryLog_hasSum_of_incoming
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
    (κ ρ R : ℝ) [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (U : SelectedPlaneWords)
    (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let P := packet7C3Parameters w.D
    let V := packet9PilotAmplitudeHistory w g J 0
    let z := zAt w g j
    let C := P.shellCovariance c w.L j z
    let X := gmt20NativeShellInput P c w.L z (logNormalized (V j))
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let word (p : SelectedScalarInputWord) :=
      finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        (Fin.elim0 : Fin 0 → ℤ × ℤ) (U p.1.val 0 p.2 Fin.elim0)
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1) →
    (∀ A, b.coord u (Q A) = b.coord u A) →
    scalarPart (V j) ≠ 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    (∀ f β, Even f → 0 < f → IsFiniteMeasure (U f 0 β Fin.elim0).variation) →
    (∀ v, HasSum (fun p => b.coord v (Q (word p))) (b.coord v (Q X))) →
    (∑' r, finiteWindowGroupedCutMass w g j κ ρ R R U Fin.elim0
      (Fin.elim0 : Fin 0 → Fin (r+1))) < ⊤ →
    HasSum (fun p : Σ r, FiniteWindowGroupedCutIndex r =>
      finiteWindowGroupedCutRead w g j U Fin.elim0 Fin.elim0
        (Fin.elim0 : Fin 0 → Fin (p.1+1)) u p.2) (b.coord u (logNormalized (V (j+1)))) := by
  classical
  intro c T P V z C X Q b word hNeutral hMask hVac hVacLog hV hRows hMass
  have hX : scalarPart (substitute X) = 0 := by
    rw [scalarPart_substitute]
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero P c w.L z _
      (scalarPart_logNormalized hVac)
  have hEven : parityMap _ (splitAlg (substitute X)) = splitAlg (substitute X) := by
    have hV := packet8_finiteWindowAmplitudeHistory_even w g J 0 j
    have hLog := packet9HistoryLogNormalized_even hV
    unfold X gmt20NativeShellInput
    apply parityMap_split_substitute_rescaleEven
    rw [map_sub, show parityMap _ (logNormalized (V j)) = logNormalized (V j) from hLog,
      parityMap_localQuadratic]
  let L (r : ℕ) := b.coord u (stepLogCoefficient C (substitute X) (r+1))
  have hResum : HasSum L (b.coord u (logNormalized (V (j+1)))) :=
    (stepLog_coord_hasSum_of_vacuumLog C hX hEven hVacLog).2 u hu
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let d (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
  let ν (p : I) := finiteWindowGroupedCutMeasure w g j U Fin.elim0 Fin.elim0 p.2.1 p.2.2
  let F (p : I) := finiteWindowGroupedCutRead w g j U Fin.elim0 Fin.elim0 Fin.elim0 u p.2
  have hRaw : nativeJetFamilyMass (fun p : I => (K p).degree) T κ ρ R R d ν < ⊤ := by
    unfold nativeJetFamilyMass
    rw [ENNReal.tsum_sigma']
    exact hMass
  let (p : I) : IsFiniteMeasure (ν p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ hR
      (K p).degree_pos (d p) (ν p) ((ENNReal.le_tsum p).trans_lt hRaw)
  have hDir (p : I) (l : Fin (K p).degree) : (d p l).length ≤ 2 :=
    PlaneContract.selectedPlaneDirections_length_le_two
      ((p.2.1 ((K p).pick (.inr (.inr l))).1).2 ((K p).pick (.inr (.inr l))).2)
  obtain ⟨E,hE,hBound⟩ := finiteWindowTransferWord_coord_envelope_of_mass w
    (fun p : I => (K p).degree) κ ρ R R hκ hρ hR u hu (fun p => (K p).colors) d hDir ν hRaw
  have hAbs : Summable (fun p : I => ‖F p‖) :=
    tsum_enorm_ne_top_iff_summable_norm.mp
      ((ENNReal.tsum_le_tsum (hBound (Fin.elim0 : Fin 0 → ℤ × ℤ))).trans_lt hE).ne
  have hOrder (r : ℕ) : HasSum (fun p : FiniteWindowGroupedCutIndex r => F ⟨r,p⟩) (L r) := by
    have h := finiteWindowGroupedLogOrder_hasSum_of_incoming w g j κ ρ R R hκ hρ hR
      U (Fin.elim0 : Fin 0 → Fin 3) (Fin.elim0 : Fin 0 → ℤ × ℤ)
      (Fin.elim0 : Fin 0 → Fin (r+1)) u hu
      (fun x => (hNeutral x).trans (Fin.prod_univ_zero _).symm)
      (fun f n β χ hf hp hn => by
        have he : n = 0 := Nat.eq_zero_of_le_zero hn
        subst n
        rw [show χ = Fin.elim0 from Subsingleton.elim _ _]
        exact hV f β hf hp)
      (fun _ => X) (fun _ v => hRows v) hMask ((ENNReal.le_tsum r).trans_lt hMass)
    rw [show L r = _ from by
      unfold L
      rw [stepLogCoefficient_eq_cumulant, map_smul, map_smul, smul_eq_mul]]
    exact h
  exact hResum.sigma_of_hasSum hOrder hAbs.of_norm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

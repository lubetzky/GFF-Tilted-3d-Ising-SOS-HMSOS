-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialGrouped
public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialGroupedRead
public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialCoordinateSum
public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialRegularity
public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialRelabel
import all TiltedIsing.Impl.RG.PlaneShellCard

/-! # Finite-window bound of the actual prepared stage-zero jet -/

public section

open Filter MeasureTheory Metric
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped ENNReal NNReal SchwartzMap BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun Packet7R1

/-- The signed UV row price bounds the actual prepared stage-zero mixed jet
at any list of source labels, given the cutoff spatial profile norms. -/
theorem packet9PreparedStageZeroJetMass_le_of_seedPrice_and_profileBounds
    (w : Window) (g : ℝ) {m n : ℕ} (a : Fin (n+1) → Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (hStop : 0 < jointStop w)
    {R : ℝ≥0} (hR : 0 < R) (hg : ‖(g : ℂ)‖ < R)
    (hN : packet7InitialRadius w.D ≤ gmt20NativeUVRadius w.M)
    (hVac : ∀ u ∈ closedBall (0 : ℂ) R,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
        (packet7InitialRadius w.D) packet7Gaussian u w.L w.M) ≠ 0)
    (k : ℤ) (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (top : NativeUVC3TopDilation) (N : ℕ) (hCut : (w.M : ℤ) = (N : ℤ)+k+1)
    (hTop : ∀ q, (packet7C3Parameters w.D).uvCutoff w.L ((N : ℤ)+k+1) q =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2)*w.L) top N q)
    (hTopN : 1 ≤ N) (hSide : 1 ≤ packet7InitialRadius w.D / 2 * w.L)
    (H κ ρ d : ℝ) (hH : 0 ≤ H) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hHρ : H ≤ ρ)
    (hd : 1 ≤ d) (hz : ‖(1 + zAt w g 0)⁻¹‖ ≤ d)
    (γ σ K A B : ℝ≥0∞) (hσ : σ ≠ 0) (hσt : σ ≠ ⊤) (hK : K < ⊤)
    (hA : A < ⊤) (hB : B < ⊤) (C : Fin (n+1) → ℝ) :
    let P := packet7C3Parameters w.D
    let s := packet7InitialRadius w.D / 2
    let T := s * w.L
    let hs := packet7InitialRadius_half_pos w.D
    let hT := mul_pos hs w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    let mass := nativeUVC3TopSteinerInputMass T s hT hs top N 0 κ ((8*ρ)*d)
    let Z (ω : Fin (n+1) → ℤˣ) (i : Fin (n+1)) := packet7C3WardSpatialProfile T
      (packet7C3WardTransferSet w.L w.M)
      (packet7C3WardPeriodizedFourier w.D w.L (packet8ProfileFourier (J (a i) (decide (ω i = 1)))))
    let e (f : ℕ) : ℝ≥0∞ := ((8 : ℝ≥0∞)⁻¹)^f * (K * ((σ^(n+1))⁻¹ * A))
    ‖(g : ℂ) / P.discriminant‖ₑ ≤ γ →
    (∀ ω : Fin (n+1) → ℤˣ, ‖((n+1).factorial : ℂ) *
      (∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹)‖ₑ ≤ K) →
    referenceUV_uvJointMass γ σ mass ≤ A →
    (∀ ω i x, ‖Z ω i x‖ ≤ C i) →
    (∀ ω, (∫⁻ x, ‖Z ω 0 x‖ₑ) * (∏ i : Fin n, ENNReal.ofReal (C i.succ)) ≤ B) →
    packet9PreparedJetMass w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
      (stagedSeminormOf w H) 0 a ≤ (B * ∑' p : StagedInitialWordIndex (n+1), e p.1.val).toReal := by
  classical
  intro P s T hs hT mass Z e hCoupling hCal hMass hC hNorm
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < (1 : ℝ)*T) := ⟨mul_pos zero_lt_one hT⟩
  let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
  let X := iteratedFDeriv ℂ (n+1) (packet9PreparedShellCoordinates w g F 0) 0
    (fun i => Pi.single (a i) 1)
  have hBall : (g : ℂ) ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall, dist_zero_right]
    exact hg.le
  obtain ⟨hAnalytic, hTame⟩ := packet9PreparedStageZero_regular_of_uvVacuum w g J hStop (hVac _ hBall)
  obtain ⟨he, V, hV, hVar, hSetwise, hPrice⟩ :=
    stagedInitialGroupedWords_of_commonPrice w g top N (n+1) κ ρ d hκ hρ hd γ σ K A
      hσ hσt hK hA hz hCoupling hCal hMass
  letI (p : StagedInitialWordIndex (n+1)) : IsFiniteMeasure (V p).variation := hV p
  have hRelabeled : packet9BareProfileFourier (J ∘ a) (packet9InitialDensity w.D g) = F ∘ a := rfl
  have hRead := stagedInitialCoordinate_hasSum_of_degreeRead w V Z X (hTame (n+1) _)
  have hSums := hRead (fun S h => by
    let p (β : Fin S.card → Bool × Bool) (ω : Fin (n+1) → ℤˣ) :
        StagedInitialWordIndex (n+1) := ⟨⟨S.card, h⟩, β, ω⟩
    have hS : S.Nonempty := Finset.card_pos.mp h.2
    have hGrouped := packet9StageZero_preparedCoord_eq_groupedWords_of_setwise w g (Nat.succ_pos n)
      (J ∘ a) hStop hR hg hN hVac k hk top N hCut hTop hTopN hSide hS
      (fun β ω => V (p β ω)) (fun β ω => hV (p β ω))
      (fun β ω => hVar (p β ω)) (fun β ω => hSetwise (p β ω))
    change _ = X S
    rw [show X S = _ from packet9PreparedStageZero_basisJet_eq_mixedDerivative_relabel
      w g F a hAnalytic.contDiffAt S, ← hRelabeled]
    simpa only [p, Z, Function.comp_apply, packet7C3WardRetainedTest, stagedWedge, stagedJet,
      nativeOrdinaryOccurrenceJet_nil, stagedTorus, stagedFieldUnit, s, T, P, mul_comm] using hGrouped)
  have hTotal : (∑' p, nativeJetMass T κ ρ 1 1 (fun _ => []) (V p)) ≤
      ∑' p : StagedInitialWordIndex (n+1), e p.1.val :=
    ENNReal.tsum_le_tsum hPrice
  have hFin := ENNReal.mul_lt_top hB he
  exact (stagedInitialSeminorm_le_of_markedWordSums w H κ ρ hH hκ hHρ V Z
    (fun _ _ => (packet7C3WardSpatialProfile_continuous _ _ _).measurable)
    C hC B X hNorm ((mul_le_mul' le_rfl hTotal).trans_lt hFin) hSums).trans
      (ENNReal.toReal_mono hFin.ne (mul_le_mul' le_rfl hTotal))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

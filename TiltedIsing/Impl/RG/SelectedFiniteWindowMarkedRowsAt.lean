-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowConservingAllocation
public import TiltedIsing.Impl.RG.SelectedTorusReceivingGroupedMass
import TiltedIsing.Impl.RG.SelectedFiniteWindowAmplitudeRestriction
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Fixed-depth prepared rows for the physical occurrence comparison -/

public section

open Filter MeasureTheory
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The ordered, conserving sector reads of the actual flat-profile amplitude
history. The colour weights specify the chirality amplitude of each slot.
The degree-zero restriction reads the ordinary prepared history. -/
@[expose] noncomputable def P267ConservingSectorJetsAt
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (a : Fin 3 → Bool → ℂ) : Prop :=
  let c := packet7InitialRadius w.D
  let T := c/2*w.L
  let Q := nativeReceivingLowModeProjection c w.L j
  let b := basis (irDim c w.L)
  ∀ (B : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 2 → Fin 3) (q : Fin 2 → ℤ × ℤ),
    (∀ i, packet8ProfileFourier B ((packet7C3Parameters w.D).chart
      (packet7C3WardPeriodicMode w.L (q i))) = 1) →
    let K (i : Fin 2) (χ : Bool) := a (col i) χ • ((w.L : ℂ) • B)
    let X (t : Fin 2 → ℂ) := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g K
        (fun i e => t i * if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0) j))
    ∀ (n : ℕ) (σ : Fin n → Fin 2), StrictMono σ →
      ∀ u, u.Nonempty → Even u.card → (∀ l ∈ u, InPhiBlock l) →
      (∀ Z, b.coord u (Q Z) = b.coord u Z) →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
        ∏ l, finiteWindowTransferCharacter T x (q (σ l))) →
      HasSum (fun p : SelectedScalarInputWord => b.coord u
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          (q ∘ σ) (U p.1.val n p.2 (col ∘ σ))))
        (iteratedFDeriv ℂ n (fun t => b.coord u (Q (X t))) 0 (fun l => Pi.single (σ l) 1))

/-- At any fixed depth, including the seed, the three prepared word
tables have one price before the physical period and the UV cutoff.
The word prices are at the stronger spatial weight, with a reserve
for the period comparison. -/
@[expose] noncomputable def P267MarkedRowsAt
    (D : AdaptedInfraredCutoffData) (g κ κ' ρ B : ℝ) (j : ℕ)
    (a : Fin 3 → Bool → ℂ) : Prop :=
  let R := ((2 : ℝ)^j)⁻¹
  let T (L : ℝ) := packet7InitialRadius D/2*L
  let active (p : PlaneInputIndex) := Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ 2
  0 < κ ∧ κ < κ' ∧ 0 < ρ ∧ 0 < B ∧
  ∃ (δ : ℝ) (M : PlaneInputIndex → ℝ≥0∞)
    (U : Window → SelectedPlaneWords) (V : ℝ → SelectedPlaneWords) (Y : SelectedPlaneWords),
    0 < δ ∧ (∀ p, M p < ⊤) ∧ (∑' p, envelopeActivity ρ δ j M p) < ⊤ ∧
    ENNReal.ofReal B * (∑' p, envelopeActivity ρ δ j M p) < 1 ∧
    (∀ p, active p →
      (∫⁻ x, referencePlanar_steinerWeight κ' (R • x)
        ∂(Y p.1 p.2.1 p.2.2.1 p.2.2.2).variation) ≤ M p) ∧
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
        (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      (∀ p, active p → torusReceivingWordMass (T L) κ' j (V L) p ≤ M p) ∧
      (∀ᶠ N : ℕ in atTop,
        (∀ p, active p → torusReceivingWordMass (T L) κ' j (U ⟨D,L,hL,N⟩) p ≤ M p) ∧
        P267ConservingSectorJetsAt ⟨D,L,hL,N⟩ g j (U ⟨D,L,hL,N⟩) a) ∧
      ∀ p, active p → Tendsto (fun N => VectorMeasure.etvDist
        (U ⟨D,L,hL,N⟩ p.1 p.2.1 p.2.2.1 p.2.2.2) (V L p.1 p.2.1 p.2.2.1 p.2.2.2))
        atTop (𝓝 0)) ∧
    ∀ p, active p → Tendsto (fun L : ℝ =>
      if hL : 0 < L then
        letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
          (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
        torusReceivingWordMass (T L) κ j
          (fun f m β col => V L f m β col - Y f m β col) p
      else 0) atTop (𝓝 0)

/-- The signed reads on the restricted one- and two-slot histories,
together with the ordinary read, give the ordered sector jets. -/
theorem P267ConservingSectorJetsAt.of_restrictedFlatJets
    (w : Window) (g : ℝ) (j : ℕ) (hj : j ≤ jointStop w)
    (U : SelectedPlaneWords) (a : Fin 3 → Bool → ℂ) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let prep := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
    let K {n : ℕ} (B : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin n → Fin 3)
        (i : Fin n) (χ : Bool) := a (col i) χ • ((w.L : ℂ) • B)
    (∀ (B : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 2 → Fin 3),
      ScalarHistoryRegularity w g
        (packet9BareProfileFourier (K B col) (packet9InitialDensity w.D g)) (jointStop w)) →
    (∀ (n : ℕ), n ≤ 2 → ∀ (B : 𝓢(ReferenceSamplingPlane, ℂ))
      (col : Fin n → Fin 3) (q : Fin n → ℤ × ℤ),
      (∀ i, packet8ProfileFourier B ((packet7C3Parameters w.D).chart
        (packet7C3WardPeriodicMode w.L (q i))) = 1) →
      ∀ u, u.Nonempty → Even u.card → (∀ l ∈ u, InPhiBlock l) →
      (∀ Z, b.coord u (Q Z) = b.coord u Z) →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
        ∏ l, finiteWindowTransferCharacter T x (q l)) →
      HasSum (fun p : SelectedScalarInputWord => b.coord u
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          q (U p.1.val n p.2 col)))
        (gmt20MixedDerivative (fun t : Fin n → ℂ => b.coord u (Q (prep (logNormalized
          (packet9PilotAmplitudeHistory w g (K B col)
            (fun i e => t i * if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0) j))))))) →
    P267ConservingSectorJetsAt w g j U a := by
  intro c T Q b prep K hReg hRead
  intro B col q hB K' X n σ hσ u hu he hPhi hQ hTransfer
  let A (i : Fin 2) (e : PilotEntry w) :=
    if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0
  let L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → PilotEntry w → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun e => A i e • ContinuousLinearMap.proj i
  have hL (t : Fin 2 → ℂ) : L t = fun i e => t i * A i e := by
    ext i e
    exact mul_comm _ _
  have hAna := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g (K B col) j
    (packet9PilotAmplitudeHistory_algCoordsAnalytic w g (K B col) (hReg B col) j hj)
    (packet9PilotAmplitudeVacuum_ne_zero w g (K B col) (hReg B col) j hj)
  have hComp := ((packet9PilotCoordsLinearMap Q.toLinearMap hAna) u).comp_of_eq
    (L.analyticAt 0) L.map_zero
  have hX : AnalyticAt ℂ (fun t => b.coord u (Q (X t))) 0 := by
    convert hComp using 1
    ext t
    rw [Function.comp_apply, hL]
    rfl
  have hJet := finiteWindowPartialAmplitudeJet_eq_restricted w g j (K B col) A σ hσ.injective
    (fun Y => b.coord u (Q Y)) hX
  exact hJet.symm ▸ hRead n (by simpa using Fintype.card_le_of_injective σ hσ.injective) B
    (col ∘ σ) (q ∘ σ) (fun i => hB (σ i)) u hu he hPhi hQ hTransfer

/-- The conserving sector reads supply the ordered mixed allocations
on the same flat profiles and transfers. -/
theorem P267ConservingSectorJetsAt.hasSum_allocated
    {w : Window} {g : ℝ} {j : ℕ} {U : SelectedPlaneWords} {a : Fin 3 → Bool → ℂ}
    (h : P267ConservingSectorJetsAt w g j U a) (hj : j ≤ jointStop w) (k : ℕ)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hU : ∀ f m β col, Even f → 0 < f → m ≤ 2 → IsFiniteMeasure (U f m β col).variation)
    (B : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 2 → Fin 3) (q : Fin 2 → ℤ × ℤ)
    (hB : ∀ i, packet8ProfileFourier B ((packet7C3Parameters w.D).chart
      (packet7C3WardPeriodicMode w.L (q i))) = 1) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let K (i : Fin 2) (χ : Bool) := a (col i) χ • ((w.L : ℂ) • B)
    let X (t : Fin 2 → ℂ) := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g K
        (fun i e => t i * if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0) j))
    ScalarHistoryRegularity w g
      (packet9BareProfileFourier K (packet9InitialDensity w.D g)) (jointStop w) →
    ∀ (i l r : Fin k) u, HasSum (fun p : SelectedScalarInputWord => b.coord u
      (Q (finiteWindowAllocatedTransferWord w U col q (![l,i] : Fin 2 → Fin k) r p)))
      (b.coord u (Q (finiteWindowGroupedMixedVertex k X i l r))) := by
  intro c Q b K X hReg
  exact finiteWindowGroupedMixedAllocation_hasSum_of_conservingSectorJets w g j k hj U col q K
    (fun _ _ => (w.L : ℂ)) hReg hModes
    (fun n σ hσ p => hU p.1.val n p.2 (col ∘ σ) p.1.property.1 p.1.property.2
      (by simpa using Fintype.card_le_of_injective σ hσ.injective))
    (h B col q hB)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

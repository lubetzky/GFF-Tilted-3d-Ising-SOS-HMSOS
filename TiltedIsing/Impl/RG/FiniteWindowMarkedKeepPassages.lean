-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedPreparedIterated
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceEnvelope
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorSectorPassage
import TiltedIsing.Impl.RG.FiniteWindowMarkedRawEnvelope
import all TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorOnIncoming
import TiltedIsing.Impl.Reference.JointStepGuards

/-! # Priced keep passages from physical incoming words -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 MarkedSuccessor

/-- The retained cut price and its signed receiving table at a physical cutoff.
The same ordered allocation is used in the measure and its Fourier read. -/
@[expose] noncomputable def packet9MarkedKeepSuccessorPriced
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (U : SelectedPlaneWords)
    {m : ℕ} (col : Fin m → Fin 3) (v : ∀ q : SectorWord m, VM q.1 m) : Prop :=
  let T := packet7InitialRadius w.D/2*w.L
  let R := ((2 : ℝ)^j)⁻¹
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
  let I := Σ r, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
  let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
  let ν := packet9MarkedPreparedRawAtRatio w.D w.L j (zAt w g j) col U
  ∃ e : I → ℝ≥0∞, (∑' p, e p) < ⊤ ∧
    (∀ p, nativeJetMass T κ (3*ρ/4) R R (dirs p) (ν p) ≤ e p) ∧
    packet9MarkedPreparedSignedRows col (zAt w g (j+1)) ν v

/-- The higher-mark keep successor has one priced table through both limits.
All source allocations use the same incoming majorant and the moving ratio trace. -/
theorem packet9MarkedKeepPassage_of_pricedIncomingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C Γ κ₀ : ℝ, 0 < C ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ κ' ρ δ : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') (hκ₀ : κ' ≤ κ₀)
      (hρ : 0 < ρ) (hΓρ : 16 * Real.sqrt Γ ≤ ρ) (hδ : 0 < δ)
      {m : ℕ}, 2 ≤ m →
      ∀ (U : {L : ℝ // 0 < L} → ℕ → SelectedPlaneWords)
        (V : {L : ℝ // 0 < L} → SelectedPlaneWords) (Y : SelectedPlaneWords)
        (M : PlaneInputIndex → ℝ≥0∞) (Z : ℕ → ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      let Side := {L : ℝ // 0 < L}
      let ell : Filter Side := comap Subtype.val atTop
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : Side) := packet7InitialRadius D/2*L.val
      let active (p : PlaneInputIndex) := Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ m
      let word (A : SelectedPlaneWords) (p : PlaneInputIndex) := A p.1 p.2.1 p.2.2.1 p.2.2.2
      let mass (η : ℝ) (L : Side) (A : SelectedPlaneWords) (p : PlaneInputIndex) :=
        letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        torusReceivingWordMass (T L) η j A p
      let x := ∑' p, packet9MarkedEnvelopeActivity m ρ δ j M p
      (∀ p, M p < ⊤) → x < ⊤ → ENNReal.ofReal (2*(C/Γ)) * x ≤ (2 : ℝ≥0∞)⁻¹ →
      (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ ≤ 1/201) →
      (∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k))) →
      (∀ k, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g k) atTop (𝓝 (Z k L))) →
      (∀ p, active p → (∫⁻ y, referencePlanar_steinerWeight κ' (R • y) ∂(word Y p).variation) ≤ M p) →
      (∀ᶠ L in ell, (∀ p, active p → mass κ' L (V L) p ≤ M p) ∧
        (∀ᶠ N : ℕ in atTop, ∀ p, active p → mass κ' L (U L N) p ≤ M p) ∧
        ∀ p, active p → Tendsto (fun N => VectorMeasure.etvDist (word (U L N) p) (word (V L) p)) atTop (𝓝 0)) →
      (∀ p, active p → Tendsto (fun L => mass κ L (V L - Y) p) ell (𝓝 0)) →
      ∀ col, Nonempty (FiniteWindowSuccessorSectorPassage D j κ κ' ρ m
        (fun w => packet9MarkedKeepSuccessorPriced w g j κ' ρ (U ⟨w.L,w.pos⟩ w.M) col)) := by
  obtain ⟨C, Γ, κ₁, hC, hΓ, hκ₁, hRaw⟩ := packet9MarkedRawCutEnvelope_of_wordPrice P
  obtain ⟨κ₂, hκ₂, hIterated⟩ := packet9MarkedPreparedIterated_of_wordPassages P
  refine ⟨C, Γ, min κ₁ κ₂, hC, hΓ, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j κ κ' ρ δ hκ hκ' hκ₀ hρ hΓρ hδ m hm U V Y M Z D Side ell R T active word mass x
    hM hx hSmall hNative hPeriod hCut hPlane hWin hDiff col
  have hκPos := hκ.trans hκ'
  have ha : 0 ≤ 3*ρ/4 := by positivity
  have hΓroot := Real.sq_sqrt (show 0 ≤ Γ from zero_le_one.trans hΓ)
  have hΓcap : Γ ≤ (ρ/4)^2 := by nlinarith [Real.sqrt_nonneg Γ]
  obtain ⟨e, he, hPrice⟩ := hRaw i j κ' (3*ρ/4) ρ δ M col hκPos.le
    (hκ₀.trans (min_le_left ..)) ha hρ hδ (by linarith) hΓcap (by linarith)
    hM hx hSmall
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hVal : Tendsto (Subtype.val : Side → ℝ) ell atTop := tendsto_comap
  have hSize := (hVal.const_mul_atTop hR).eventually_ge_atTop 1
  have hRatio := hVal.eventually (cutoff_guards_of_ratioPassages D g j Z hNative hPeriod hCut)
  have hWordFinite (L : Side) (A : SelectedPlaneWords) (p : PlaneInputIndex) (hp : active p)
      (h : mass κ' L A p ≤ M p) : IsFiniteMeasure (word A p).variation := by
    let : Fact (0 < R*T L) := ⟨mul_pos hR
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    exact wordFinite_of_torusMass (T L) R κ' hκPos.le hp.2.1 _ (h.trans_lt (hM p))
  have hBounds (p : PlaneInputIndex) (hp : active p) :
      ∃ c, c < ⊤ ∧ ∀ᶠ L in ell, mass κ L (V L) p ≤ c ∧ mass κ L Y p ≤ c := by
    refine ⟨M p, hM p, ?_⟩
    filter_upwards [hWin] with L hL
    letI : Nonempty (Slots p.1 p.2.1) := ⟨.inl ⟨0,hp.2.1⟩⟩
    let : Fact (0 < R*T L) := ⟨mul_pos hR
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    refine ⟨(lintegral_mono (fun y => referenceTorus_torusSteinerWeight_mono
      (R*T L) hκ'.le (R • y))).trans (hL.1 p hp), ?_⟩
    exact (lintegral_mono (fun y => (referencePlanar_torusSteinerWeight_le_planar
      (R*T L) κ hκ.le (R • y)).trans
      (referencePlanar_steinerWeight_mono_parameter κ' κ hκ'.le (R • y)))).trans (hPlane p hp)
  let I := Σ r, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r
  have hCutPrice : ∀ᶠ L in ell, ∀ᶠ N : ℕ in atTop,
      let w : Window := ⟨D,L.val,L.property,N⟩
      letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      letI : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
      ∀ p : I, nativeJetMass (T L) κ' (3*ρ/4) R R
        ((finiteWindowGroupedCut p.2.2.1 p.2.2.2).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2))
        (packet9MarkedPreparedRawAtRatio D L.val j (zAt w g j) col (U L N) p) ≤ e p := by
    filter_upwards [hSize,hRatio,hWin] with L hSize hRat hWin
    filter_upwards [(hRat L.property).2.2.2.2,hWin.2.1] with N hRat hN
    let w : Window := ⟨D,L.val,L.property,N⟩
    exact fun p => (hPrice L.val L.property (zAt w g j) (U L N) hSize hRat.1
      (fun p he hp hm => hN p ⟨he,hp,hm⟩) p).2
  obtain ⟨u,v,y,E,hE,hTables,hY,hLimit⟩ := hIterated i g j κ κ' ρ hκ hκ'
    (hκ₀.trans (min_le_right ..)) hρ U V Y hm col Z hNative hPeriod hCut
    (fun p hp => (hPlane p hp).trans_lt (hM p)) hBounds hDiff
    (hWin.mono fun L hL => ⟨hL.2.1.mono fun N hN p hp => hWordFinite L (U L N) p hp (hN p hp),
      hL.2.2⟩) e he hCutPrice
  refine ⟨⟨u,v,y,E,hE,hY,?_,hLimit⟩⟩
  filter_upwards [hTables,hCutPrice] with L hL hPrice
  exact ⟨hL.2.1,(hL.2.2.1.and hPrice).mono fun N hN => ⟨⟨e,he,hN.2,hN.1.1⟩,hN.1.2⟩,
    hL.2.2.2⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

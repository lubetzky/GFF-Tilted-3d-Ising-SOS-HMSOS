-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredTerminalTuple
import TiltedIsing.Impl.RG.SelectedPreparedHistoryWeightedLimit
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import all TiltedIsing.Impl.RG.DensityTransferTerminalMasked
import TiltedIsing.Impl.RG.DensityWardSingletonOrderSum

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The plane history sum with no retained fermions and two ordered source slots. -/
@[expose] noncomputable def terminalPlaneAnchoredHistorySum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {r q t : ℕ} {f src : Fin (r+1) → ℕ} (ht : t = 0)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ k, Fin (f k))
    (χ ψ : Fin q → Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (keep : Fin 2 ≃ Σ k, Fin (src k))
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :
    VectorMeasure (Pos 0 2) ℂ := by
  subst t
  exact ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
    nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
      A pick H 0 χ ψ dirs keep (.inr 1) U 1

/-- The plane tuple uses the same signed Wick histories and second-source
anchor as the finite-volume tuple. -/
@[expose] noncomputable def p8TerminalPlaneAnchoredTuple
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {r : ℕ} {f src : Fin (r+1) → ℕ}
    (β : ∀ k, Fin (f k) → Bool × Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (keep : Fin 2 ≃ Σ k, Fin (src k))
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :
    VectorMeasure (Pos 0 2) ℂ := by
  classical
  let slots : ∀ k, Fin (f k) → Option (Fin 0) := fun _ _ => none
  let role := referenceUV_torusPlacedRole β slots
  have ht : firstTreeRoleCount role .external = 0 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (nativeCenteredExternalLabels β slots (fun a => Fin.elim0 a))
  exact if hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
    let pick := centeredProjectedWickSlot β slots hb
    terminalPlaneAnchoredHistorySum D g j ht A pick
      (fun l => (β (pick (.inl l)).1 (pick (.inl l)).2).1)
      (fun l => (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1) dirs keep U
  else 0

/-- With moving incoming words, the signed terminal tuple converges in
total variation to its plane counterpart on the same ordered carrier. -/
theorem p8TerminalAnchoredTuple_tendsto_plane_of_movingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
    let D := packet7C3SelectedChart P i
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {r : ℕ} {f src : Fin (r+1) → ℕ}
      (β : ∀ k, Fin (f k) → Bool × Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
    (∀ k l, (dirs k l).length ≤ 2) → (∀ k, Even (f k)) →
    ∀ (keep : Fin 2 ≃ Σ k, Fin (src k)), (∀ k, Nonempty (Fin (f k) ⊕ Fin (src k))) →
    let Side := {L : ℝ // 0 < L}
    let l := comap (Subtype.val : Side → ℝ) atTop
    let T (L : Side) := packet7InitialRadius D / 2 * L.val
    let R : ℝ := ((2 : ℝ)^j)⁻¹
    let Word := ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ
    ∀ (U : Word) (V : Side → Word) [∀ k, IsFiniteMeasure (U k).variation]
      [∀ L k, IsFiniteMeasure (V L k).variation]
      (M : ℝ≥0∞), M ≠ ⊤ →
    ∀ (ε : Side → ℝ≥0∞), Tendsto ε l (𝓝 0) →
    ∀ κ, 0 ≤ κ → κ ≤ cap →
    (∀ k, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation) < ⊤) →
    (∀ᶠ L in l,
      letI : Fact (0 < R * T L) := ⟨mul_pos (by positivity)
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      ∀ k, let w y := referenceUV_torusSteinerWeight (R * T L) κ (R • y)
      (∫⁻ y, w y ∂(U k).variation) ≤ M ∧
      (∫⁻ y, w y ∂(V L k).variation) ≤ M ∧
      (∫⁻ y, w y ∂(V L k - U k).variation) ≤ ε L) →
    Tendsto (fun L : Side =>
      letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      (p8TerminalAnchoredTuple D g j L.val β dirs keep (V L)).etvDist
        (p8TerminalPlaneAnchoredTuple D g j β dirs keep U)) l (𝓝 0) := by
  classical
  obtain ⟨cap, hCap, hLimit⟩ := packet8_selectedPlacedHistory_weightedVariation_of_movingInputs P
  refine ⟨cap, hCap, ?_⟩
  intro i g j D hz r f src β dirs hd hf keep hSlots Side l T R Word U V _ _ M hM ε hε κ hκ hκCap
    hPlane hIncoming
  let htInst (L : Side) : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  have hPlaced {q t : ℕ} (ht : t = 0)
      (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
      (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ k, Fin (f k))
      (hb : A.blackVertex = fun k => (pick (.inl k)).1)
      (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
      (χ ψ : Fin q → Bool) :
      Tendsto (fun L : Side =>
        letI := htInst L
        (terminalAnchoredHistorySum D g j L.val ht A pick χ ψ dirs keep (V L)).etvDist
          (terminalPlaneAnchoredHistorySum D g j ht A pick χ ψ dirs keep U)) l (𝓝 0) := by
    subst t
    let H := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let e (k : Fin 0) : GeneratorSpace 0 := Pi.single (nativeCenteredRetainedGenerator k) 1
    let u := Finset.univ.image (@nativeCenteredRetainedGenerator 0)
    let rowT (L : Side) (h : H) :=
      letI := htInst L
      nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L.val)
        A pick h 0 χ ψ dirs keep (.inr 1) (V L) 1
    let rowP (h : H) := nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
      A pick h 0 χ ψ dirs keep (.inr 1) U 1
    have hRow (h : H) : Tendsto (fun L => (rowT L h).etvDist (rowP h)) l (𝓝 0) := by
      have hWeighted := hLimit i g j hz A pick hb hw h 0 χ ψ dirs hd keep (.inr 1)
        e u (nativeCenteredRetainedWord_coord_eq_one 0) hSlots U 1 hf (by simp) V M hM ε hε
        κ hκ hκCap hPlane hIncoming
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWeighted (fun _ => zero_le)
      intro L
      letI := htInst L
      letI : Fact (0 < R * T L) := ⟨mul_pos (by positivity) Fact.out⟩
      change (rowT L h - rowP h).variation Set.univ ≤ _
      calc
        _ = ∫⁻ _, 1 ∂(rowT L h - rowP h).variation := lintegral_one.symm
        _ ≤ ∫⁻ z, referenceUV_torusSteinerWeight (R*T L) κ (R • z)
            ∂(rowT L h - rowP h).variation :=
          lintegral_mono fun _ => referenceUV_torusSteinerWeight_one_le _ _ hκ _
    have hSum : Tendsto (fun L => ∑ h : H, (rowT L h).etvDist (rowP h)) l (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun h _ => hRow h)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => zero_le)
    intro L
    change ((∑ h, rowT L h).etvDist (∑ h, rowP h)) ≤ _
    rw [VectorMeasure.etvDist, ← Finset.sum_sub_distrib]
    simpa only [Measure.finsetSum_apply, VectorMeasure.etvDist] using
      (VectorMeasure.variation_finsetSum_le Finset.univ (fun h => rowT L h - rowP h)) Set.univ
  let slots : ∀ k, Fin (f k) → Option (Fin 0) := fun _ _ => none
  let role := referenceUV_torusPlacedRole β slots
  by_cases hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · have ht : firstTreeRoleCount role .external = 0 := by
      simpa only [Fintype.card_fin] using Fintype.card_congr
        (nativeCenteredExternalLabels β slots (fun a => Fin.elim0 a))
    let pick := centeredProjectedWickSlot β slots hbal
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hbal)
    have h := hPlaced ht A pick rfl rfl
      (fun l => (β (pick (.inl l)).1 (pick (.inl l)).2).1)
      (fun l => (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1)
    refine h.congr ?_
    intro L
    dsimp only
    unfold p8TerminalAnchoredTuple p8TerminalPlaneAnchoredTuple
    dsimp only [role, slots] at hbal
    simp only [dite_eq_left hbal] <;> rfl
  · refine (tendsto_const_nhds : Tendsto (fun _ : Side => (0 : ℝ≥0∞)) l (𝓝 0)).congr ?_
    intro L
    unfold p8TerminalAnchoredTuple p8TerminalPlaneAnchoredTuple
    dsimp only [role, slots] at hbal
    simp only [dite_eq_right hbal, VectorMeasure.etvDist_self]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
